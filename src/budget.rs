//! One cooperative budget for the complete module, including failed candidates.
use super::{Diagnostic, E, Kind, N, R};
use std::{
    cell::RefCell,
    time::{Duration, Instant},
};

#[derive(Clone, Debug)]
pub struct Limits {
    pub millis: u64,
    pub memory_mb: usize,
    pub candidates: usize,
    pub steps: usize,
    pub nodes: usize,
    pub depth: usize,
    pub source_bytes: usize,
    pub integer_bits: u64,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            millis: 10_000,
            memory_mb: 256,
            candidates: 256,
            steps: 5_000_000,
            nodes: 200_000,
            depth: 128,
            source_bytes: 256 * 1024,
            integer_bits: 65_536,
        }
    }
}
#[derive(Clone, Debug, Default)]
pub struct Stats {
    pub candidates: usize,
    pub steps: usize,
    pub nodes: usize,
    pub calls: usize,
    pub elapsed_ms: u128,
}
struct State {
    limits: Limits,
    stats: Stats,
    start: Instant,
    failed: Option<Diagnostic>,
    phase: String,
}
thread_local! {static STATE:RefCell<Option<State>>=const{RefCell::new(None)};}
pub struct Scope;
impl Scope {
    pub fn new(limits: Limits) -> Self {
        STATE.with(|s| {
            assert!(s.borrow().is_none(), "nested verification budget");
            *s.borrow_mut() = Some(State {
                limits,
                stats: Stats::default(),
                start: Instant::now(),
                failed: None,
                phase: "parsing module".into(),
            })
        });
        Self
    }
}
impl Drop for Scope {
    fn drop(&mut self) {
        STATE.with(|s| *s.borrow_mut() = None)
    }
}
fn with<T>(f: impl FnOnce(&mut State) -> R<T>, fallback: T) -> R<T> {
    STATE.with(|s| match &mut *s.borrow_mut() {
        Some(s) => {
            if let Some(error) = &s.failed {
                return Err(error.clone());
            }
            let result = f(s);
            match result {
                Err(error) => {
                    let error = error.context(format!("at {}", s.phase));
                    s.failed = Some(error.clone());
                    Err(error)
                }
                Ok(v) => Ok(v),
            }
        }
        None => Ok(fallback),
    })
}
fn limit(resource: &str) -> Diagnostic {
    Diagnostic::budget(resource)
}
fn time(s: &State) -> R<()> {
    if s.start.elapsed() >= Duration::from_millis(s.limits.millis) {
        Err(limit("time"))
    } else {
        Ok(())
    }
}
pub fn tick() -> R<()> {
    with(
        |s| {
            time(s)?;
            s.stats.steps = s.stats.steps.saturating_add(1);
            if s.stats.steps > s.limits.steps {
                return Err(limit("steps"));
            }
            Ok(())
        },
        (),
    )
}
pub fn candidate() -> R<()> {
    with(
        |s| {
            time(s)?;
            s.stats.candidates = s.stats.candidates.saturating_add(1);
            if s.stats.candidates > s.limits.candidates {
                return Err(limit("candidates"));
            }
            Ok(())
        },
        (),
    )
}
pub fn call() -> R<()> {
    with(
        |s| {
            s.stats.calls += 1;
            time(s)
        },
        (),
    )
}
pub fn remaining_ms() -> R<u64> {
    with(
        |s| {
            time(s)?;
            Ok(s.limits
                .millis
                .saturating_sub(s.start.elapsed().as_millis() as u64)
                .max(1))
        },
        1000,
    )
}
pub fn memory_mb() -> usize {
    STATE.with(|s| s.borrow().as_ref().map_or(256, |s| s.limits.memory_mb))
}
pub fn stats() -> Stats {
    STATE.with(|s| {
        s.borrow().as_ref().map_or_else(Stats::default, |s| {
            let mut v = s.stats.clone();
            v.elapsed_ms = s.start.elapsed().as_millis();
            v
        })
    })
}
pub fn source(n: usize) -> R<()> {
    with(
        |s| {
            time(s)?;
            if n > s.limits.source_bytes {
                return Err(limit("source bytes"));
            }
            Ok(())
        },
        (),
    )
}
pub fn depth(n: usize) -> R<()> {
    with(
        |s| {
            time(s)?;
            if n > s.limits.depth {
                return Err(limit("expression depth"));
            }
            Ok(())
        },
        (),
    )
}
pub fn integer(n: &N) -> R<()> {
    bits(n.bits())
}
pub fn bits(n: u64) -> R<()> {
    with(
        |s| {
            time(s)?;
            if n > s.limits.integer_bits {
                return Err(limit("integer bits"));
            }
            Ok(())
        },
        (),
    )
}
pub fn text(n: usize) -> R<()> {
    with(
        |s| {
            time(s)?;
            // Bound serialized formulas independently of the OS process memory cap.
            if n > s.limits.nodes.saturating_mul(128) {
                return Err(limit("formula bytes"));
            }
            Ok(())
        },
        (),
    )
}
pub fn charge(x: &E) -> R<()> {
    fn visit(x: &E, d: usize, n: &mut usize) -> R<()> {
        depth(d)?;
        *n = n.saturating_add(1);
        for a in &x.1 {
            visit(a, d + 1, n)?
        }
        Ok(())
    }
    let mut n = 0;
    visit(x, 1, &mut n)?;
    with(
        |s| {
            s.stats.nodes = s.stats.nodes.saturating_add(n);
            if s.stats.nodes > s.limits.nodes {
                return Err(limit("formula nodes"));
            }
            Ok(())
        },
        (),
    )
}
pub fn terminal(d: &Diagnostic) -> bool {
    matches!(d.kind, Kind::Budget { .. })
}

pub fn phase(label: impl Into<String>) -> R<()> {
    let label = label.into();
    with(
        |s| {
            s.phase = label;
            Ok(())
        },
        (),
    )
}
