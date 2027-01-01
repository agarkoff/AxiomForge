#![cfg(windows)]
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!(
            "axiom-stage6c-{}-{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}
impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn z3() -> Option<String> {
    if let Ok(path) = std::env::var("AXIOM_Z3")
        && Path::new(&path).exists()
    {
        return Some(path);
    }
    let local = Path::new(env!("CARGO_MANIFEST_DIR")).join(".tools/bin/z3.exe");
    if local.exists() {
        return Some(local.to_string_lossy().into_owned());
    }
    None
}

fn axiom(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_axiom"))
        .args(args)
        .output()
        .unwrap()
}
fn stderr_text(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).trim().to_string()
}
fn stdout_text(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}
fn run_with_env(path: &Path, args: &[&str], env: &[(&str, &str)]) -> Output {
    let mut command = Command::new(path);
    command.args(args);
    command
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped());
    for (key, value) in env {
        command.env(key, value);
    }
    command.output().unwrap()
}
fn compile_source(temp: &Temp, name: &str, source: &str, z3: &str) -> PathBuf {
    let src = temp.file(&format!("{name}.ax"));
    fs::write(&src, source).unwrap();
    let exe = temp.file(&format!("{name}.exe"));
    let out = axiom(&[
        "compile",
        src.to_str().unwrap(),
        "--z3",
        z3,
        "--time-ms",
        "20000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{name}: {}", stderr_text(&out));
    exe
}
fn compile_example(temp: &Temp, file: &str, z3: &str) -> PathBuf {
    let src = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join(file);
    let exe = temp.file("program.exe");
    let out = axiom(&[
        "compile",
        src.to_str().unwrap(),
        "--z3",
        z3,
        "--time-ms",
        "20000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{file}: {}", stderr_text(&out));
    exe
}

fn metric(stderr: &str, prefix: &str) -> Option<usize> {
    stderr.lines().find_map(|line| {
        line.split_whitespace()
            .find_map(|part| part.strip_prefix(prefix))
            .and_then(|v| v.parse::<usize>().ok())
    })
}

#[test]
fn async_tasks_channels_and_cancellation_work() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = compile_example(&temp, "async_tasks.ax", &z3);
    let run = run_with_env(
        &exe,
        &[],
        &[("AXIOM_ARENA_STATS", "1"), ("AXIOM_TASK_STATS", "1")],
    );
    assert!(run.status.success(), "{}", stderr_text(&run));
    let stdout = stdout_text(&run);
    assert!(stdout.contains("result=21 doubled=42"), "{stdout}");
    assert!(stdout.contains("cancelled=-1"), "{stdout}");
    let stderr = stderr_text(&run);
    assert!(stderr.contains("global_peak_live="), "{stderr}");
    let task_created = stderr
        .lines()
        .find_map(|line| line.strip_prefix("tasks: "))
        .expect("task stats");
    assert!(task_created.contains("created=2"), "{task_created}");
    assert!(task_created.contains("live=0"), "{task_created}");
}

#[test]
fn cancelled_thousands_of_tasks_keep_peak_live_bounded() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = compile_example(&temp, "async_cancel.ax", &z3);
    let env = [("AXIOM_ARENA_STATS", "1"), ("AXIOM_TASK_STATS", "1")];
    let short = run_with_env(&exe, &["10"], &env);
    assert!(short.status.success(), "{}", stderr_text(&short));
    let long = run_with_env(&exe, &["1000"], &env);
    assert!(long.status.success(), "{}", stderr_text(&long));

    let short_out = stdout_text(&short);
    let long_out = stdout_text(&long);
    assert!(short_out.contains("rounds=10 cancelled=10"), "{short_out}");
    assert!(
        long_out.contains("rounds=1000 cancelled=1000"),
        "{long_out}"
    );

    let short_err = stderr_text(&short);
    let long_err = stderr_text(&long);
    let short_peak = metric(&short_err, "global_peak_live=").expect("short global peak");
    let long_peak = metric(&long_err, "global_peak_live=").expect("long global peak");
    assert!(
        long_peak <= short_peak + 1,
        "peak_live grew with task count: short={short_peak} long={long_peak}\n{long_err}"
    );
    let short_live = metric(&short_err, "global_live=").expect("short global live");
    let long_live = metric(&long_err, "global_live=").expect("long global live");
    assert_eq!(
        short_live, long_live,
        "live objects leaked across cancelled tasks\n{long_err}"
    );
    let short_alloc = metric(&short_err, "allocations=").expect("short allocations");
    let long_alloc = metric(&long_err, "allocations=").expect("long allocations");
    assert!(
        long_alloc > short_alloc + 5000,
        "expected long trace to allocate for every round: {short_alloc} vs {long_alloc}"
    );

    let task_line = |text: &str| -> String {
        text.lines()
            .find_map(|line| line.strip_prefix("tasks: "))
            .unwrap_or_default()
            .to_string()
    };
    let short_tasks = task_line(&short_err);
    let long_tasks = task_line(&long_err);
    assert!(short_tasks.contains("created=10"), "{short_tasks}");
    assert!(long_tasks.contains("created=1000"), "{long_tasks}");
    assert!(long_tasks.contains("finished=1000"), "{long_tasks}");
    assert!(long_tasks.contains("live=0"), "{long_tasks}");
    let peak_tasks = |line: &str| -> usize {
        line.split_whitespace()
            .find_map(|part| part.strip_prefix("peak_live="))
            .and_then(|v| v.parse().ok())
            .unwrap_or(usize::MAX)
    };
    assert!(
        peak_tasks(&long_tasks) <= 2,
        "task entries accumulated: {long_tasks}"
    );
}

#[test]
fn await_timeout_returns_none_and_keeps_task_alive() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
proc sleeper(ms: Integer) -> Integer
    effects async, clock
    require ms >= 0
    ensure result == ms
{
    call sleep_ms(ms);
    return ms;
}

entry proc main(ms: Integer, timeout: Integer)
    effects async, clock, console
    require ms >= 0 and timeout >= 0
    ensure true
{
    let t: Task<Integer> = spawn sleeper(ms);
    let first: Option<Integer> = call await_timeout(t, timeout);
    let early: Integer = match first {
        Some(v) => 1,
        None => 0
    };
    var done: Integer := -1;
    if early == 0 {
        let second: Option<Integer> = call await(t);
        done := match second {
            Some(v) => v,
            None => -1
        };
    } else {
        done := match first {
            Some(v) => v,
            None => -1
        };
    }
    call println(\"early=\" + int_to_text(early) + \" done=\" + int_to_text(done));
}
";
    let exe = compile_source(&temp, "await_timeout", source, &z3);
    let timed_out = run_with_env(&exe, &["80", "5"], &[]);
    assert!(timed_out.status.success(), "{}", stderr_text(&timed_out));
    assert_eq!(stdout_text(&timed_out), "early=0 done=80");
    let finished = run_with_env(&exe, &["5", "80"], &[]);
    assert!(finished.status.success(), "{}", stderr_text(&finished));
    assert_eq!(stdout_text(&finished), "early=1 done=5");
}

#[test]
fn nested_spawn_is_cancelled_and_joined_with_parent() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
proc leaf(gate: Channel<Integer>) -> Integer
    effects async
    ensure true
{
    let v: Option<Integer> = call channel_recv(gate);
    return 1;
}

proc mid(started: Channel<Text>, gate: Channel<Integer>) -> Integer
    effects async
    ensure true
{
    let child: Task<Integer> = spawn leaf(gate);
    call channel_send(started, \"mid\");
    let v: Option<Integer> = call channel_recv(gate);
    let r: Option<Integer> = call await(child);
    return 2;
}

entry proc main()
    effects async, console
    ensure true
{
    let started: Channel<Text> = call channel_new();
    let gate: Channel<Integer> = call channel_new();
    let t: Task<Integer> = spawn mid(started, gate);
    let ack: Option<Text> = call channel_recv(started);
    call cancel(t);
    let r: Option<Integer> = call await(t);
    call println(match r {
        Some(v) => \"some\",
        None => \"none\"
    });
}
";
    let exe = compile_source(&temp, "nested_cancel", source, &z3);
    let run = run_with_env(
        &exe,
        &[],
        &[("AXIOM_ARENA_STATS", "1"), ("AXIOM_TASK_STATS", "1")],
    );
    assert!(run.status.success(), "{}", stderr_text(&run));
    assert_eq!(stdout_text(&run), "none");
    let stderr = stderr_text(&run);
    let task_line = stderr
        .lines()
        .find_map(|line| line.strip_prefix("tasks: "))
        .expect("task stats");
    assert!(task_line.contains("created=2"), "{task_line}");
    assert!(task_line.contains("finished=2"), "{task_line}");
    assert!(task_line.contains("live=0"), "{task_line}");
    let live = metric(&stderr, "global_live=").expect("global live");
    let peak = metric(&stderr, "global_peak_live=").expect("global peak");
    assert!(live <= peak, "{stderr}");
}

#[test]
fn invalid_async_programs_are_rejected() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let cases = [
        (
            "await_int.ax",
            "entry proc main()\n    effects async\n    ensure true\n{\n    let x: Integer = call await(42);\n}\n",
            "await expects a Task<T> handle",
        ),
        (
            "channel_type.ax",
            "entry proc main()\n    effects async\n    ensure true\n{\n    let ch: Channel<Text> = call channel_new();\n    call channel_send(ch, 1);\n}\n",
            "channel_send value type mismatch",
        ),
        (
            "spawn_array.ax",
            "proc sum(a: Array<Integer>) -> Integer\n    reads a\n    require length(a) > 0\n    ensure true\n{\n    return a[0];\n}\n\nentry proc main(a: Array<Integer>)\n    effects async\n    ensure true\n{\n    let t: Task<Integer> = spawn sum(a);\n    let r: Option<Integer> = call await(t);\n}\n",
            "must not declare reads or modifies",
        ),
        (
            "effect_missing.ax",
            "entry proc main()\n    effects console\n    ensure true\n{\n    let ch: Channel<Integer> = call channel_new();\n    call channel_send(ch, 1);\n}\n",
            "effect async is used but not declared",
        ),
    ];
    for (file, source, needle) in cases {
        let path = temp.file(file);
        fs::write(&path, source).unwrap();
        let out = axiom(&[
            "check",
            path.to_str().unwrap(),
            "--z3",
            &z3,
            "--time-ms",
            "20000",
        ]);
        assert!(!out.status.success(), "{file}: expected rejection");
        let text = format!("{}{}", stdout_text(&out), stderr_text(&out));
        assert!(text.contains(needle), "{file}: {text}");
    }
}
