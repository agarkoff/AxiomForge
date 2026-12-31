//! Run verification in a supervised process. Windows Job Objects enforce the
//! aggregate committed-memory limit for the worker and its solver children.
use super::{Diagnostic, R, budget::Limits};
use std::{
    io::{Read, Write},
    process::{Child, Command, Stdio},
    time::{Duration, Instant},
};

#[cfg(windows)]
mod platform {
    use super::*;
    use std::{ffi::c_void, os::windows::io::AsRawHandle};
    #[repr(C)]
    #[derive(Default)]
    struct Basic {
        process_time: i64,
        job_time: i64,
        flags: u32,
        min_working: usize,
        max_working: usize,
        active: u32,
        affinity: usize,
        priority: u32,
        scheduling: u32,
    }
    #[repr(C)]
    #[derive(Default)]
    struct Extended {
        basic: Basic,
        io: [u64; 6],
        process_memory: usize,
        job_memory: usize,
        peak_process: usize,
        peak_job: usize,
    }
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn CreateJobObjectW(attr: *const c_void, name: *const u16) -> *mut c_void;
        fn SetInformationJobObject(
            job: *mut c_void,
            class: i32,
            info: *const c_void,
            length: u32,
        ) -> i32;
        fn AssignProcessToJobObject(job: *mut c_void, process: *mut c_void) -> i32;
        fn CloseHandle(handle: *mut c_void) -> i32;
    }
    pub struct Job(*mut c_void);
    impl Job {
        pub fn attach(child: &Child, mb: usize) -> R<Self> {
            let handle = unsafe { CreateJobObjectW(std::ptr::null(), std::ptr::null()) };
            if handle.is_null() {
                return Err(format!(
                    "cannot create resource job: {}",
                    std::io::Error::last_os_error()
                )
                .into());
            }
            let job = Self(handle);
            let mut limits = Extended::default();
            // JOB_MEMORY | KILL_ON_JOB_CLOSE. Applies to inherited solver children.
            limits.basic.flags = 0x200 | 0x2000;
            limits.job_memory = mb
                .checked_mul(1024 * 1024)
                .ok_or("memory limit too large")?;
            if unsafe {
                SetInformationJobObject(
                    job.0,
                    9,
                    &limits as *const _ as *const c_void,
                    std::mem::size_of::<Extended>() as u32,
                )
            } == 0
                || unsafe { AssignProcessToJobObject(job.0, child.as_raw_handle()) } == 0
            {
                return Err(format!(
                    "cannot enforce memory limit: {}",
                    std::io::Error::last_os_error()
                )
                .into());
            }
            Ok(job)
        }
    }
    impl Drop for Job {
        fn drop(&mut self) {
            unsafe {
                CloseHandle(self.0);
            }
        }
    }
}
#[cfg(target_os = "linux")]
mod platform {
    use super::*;
    pub struct Job;
    impl Job {
        pub fn attach(_: &Child, _: usize) -> R<Self> {
            // The address-space cap is installed in the child via pre_exec.
            Ok(Job)
        }
    }
}
#[cfg(all(not(windows), not(target_os = "linux")))]
mod platform {
    use super::*;
    pub struct Job;
    impl Job {
        pub fn attach(_: &Child, _: usize) -> R<Self> {
            Err("hard memory supervision currently requires Windows or Linux".into())
        }
    }
}
#[cfg(target_os = "linux")]
fn configure_memory_limit(command: &mut Command, mb: usize) -> R<()> {
    use std::os::unix::process::CommandExt;
    #[repr(C)]
    struct RLimit {
        rlim_cur: u64,
        rlim_max: u64,
    }
    unsafe extern "C" {
        fn setrlimit(resource: i32, rlim: *const RLimit) -> i32;
    }
    const RLIMIT_AS: i32 = 9;
    let bytes = mb
        .checked_mul(1024 * 1024)
        .ok_or("memory limit too large")? as u64;
    unsafe {
        command.pre_exec(move || {
            let limit = RLimit {
                rlim_cur: bytes,
                rlim_max: bytes,
            };
            if setrlimit(RLIMIT_AS, &limit) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    Ok(())
}
#[cfg(not(target_os = "linux"))]
fn configure_memory_limit(_command: &mut Command, _mb: usize) -> R<()> {
    Ok(())
}
fn reader(
    mut stream: impl Read + Send + 'static,
) -> std::thread::JoinHandle<std::io::Result<Vec<u8>>> {
    std::thread::spawn(move || {
        let mut bytes = Vec::new();
        // Drain output even after reaching the display cap so children never
        // block on a full pipe. A successful worker must fit the cap.
        let mut chunk = [0; 4096];
        let mut overflow = false;
        loop {
            let n = stream.read(&mut chunk)?;
            if n == 0 {
                break;
            }
            if bytes.len() + n <= 4 * 1024 * 1024 {
                bytes.extend_from_slice(&chunk[..n])
            } else {
                overflow = true
            }
        }
        if overflow {
            return Err(std::io::Error::other("output budget exceeded"));
        }
        Ok(bytes)
    })
}
pub struct Captured {
    pub success: bool,
    pub status: String,
    pub code: Option<i32>,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

pub fn supervise_capture(args: &[String], limits: &Limits) -> R<Captured> {
    let start = Instant::now();
    let mut command = Command::new(std::env::current_exe().map_err(|e| e.to_string())?);
    command
        .arg("--worker")
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        command.creation_flags(0x08000000); // CREATE_NO_WINDOW
    }
    configure_memory_limit(&mut command, limits.memory_mb)?;
    let mut child = command.spawn().map_err(|e| e.to_string())?;
    // The worker waits on stdin until the OS cap is installed.
    let job = match platform::Job::attach(&child, limits.memory_mb) {
        Ok(j) => j,
        Err(e) => {
            let _ = child.kill();
            let _ = child.wait();
            return Err(e);
        }
    };
    let mut job = Some(job);
    let stdout = reader(child.stdout.take().unwrap());
    let stderr = reader(child.stderr.take().unwrap());
    let remaining = limits
        .millis
        .saturating_sub(start.elapsed().as_millis() as u64);
    if let Err(e) = writeln!(child.stdin.take().unwrap(), "{remaining}") {
        drop(job.take());
        let _ = child.kill();
        let _ = child.wait();
        return Err(e.to_string().into());
    }
    let timed_out;
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) => {
                timed_out = start.elapsed() >= Duration::from_millis(limits.millis);
                break s;
            }
            Ok(None) => {}
            Err(e) => {
                drop(job.take());
                let _ = child.kill();
                let _ = child.wait();
                return Err(e.to_string().into());
            }
        }
        if start.elapsed() >= Duration::from_millis(limits.millis) {
            timed_out = true;
            drop(job.take());
            let _ = child.kill();
            break child.wait().map_err(|e| e.to_string())?;
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    drop(job.take());
    let out = stdout
        .join()
        .map_err(|_| "output reader failed")?
        .map_err(|e| e.to_string())?;
    let err = stderr
        .join()
        .map_err(|_| "error reader failed")?
        .map_err(|e| e.to_string())?;
    if timed_out {
        return Err(Diagnostic::budget("time"));
    }
    Ok(Captured {
        success: status.success(),
        status: status.to_string(),
        code: status.code(),
        stdout: out,
        stderr: err,
    })
}

pub fn supervise(args: &[String], limits: &Limits) -> R<()> {
    let captured = supervise_capture(args, limits)?;
    std::io::stderr()
        .write_all(&captured.stderr)
        .map_err(|e| e.to_string())?;
    if !captured.success {
        return Err(format!(
            "verification worker failed ({}); no result accepted; memory cap {} MiB",
            captured.status, limits.memory_mb
        )
        .into());
    }
    std::io::stdout()
        .write_all(&captured.stdout)
        .map_err(|e| e.to_string())?;
    Ok(())
}
