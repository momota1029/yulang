//! Compiled only into the two temporary census worktrees.
use std::{cell::RefCell, time::Instant};

#[derive(Clone, Copy)]
pub enum Phase {
    Front,
    Ordered,
    General,
    Open,
    Closed,
    Link,
    Display,
}

#[derive(Default, serde::Serialize)]
pub struct Report {
    ns: [u64; 7],
    calls: [u64; 7],
    constraints: [u64; 6],
}

struct Clock {
    last: Instant,
    phase: Phase,
    report: Report,
}

thread_local! {
    static CLOCK: RefCell<Option<Clock>> = const { RefCell::new(None) };
}

pub fn start() {
    CLOCK.with_borrow_mut(|slot| {
        *slot = Some(Clock {
            last: Instant::now(),
            phase: Phase::Front,
            report: Report::default(),
        });
    });
}

pub fn stop() -> Report {
    CLOCK.with_borrow_mut(|slot| {
        let mut clock = slot.take().unwrap();
        clock.report.ns[clock.phase as usize] += clock.last.elapsed().as_nanos() as u64;
        clock.report
    })
}

fn switch(phase: Phase, count: bool) -> Option<Phase> {
    CLOCK.with_borrow_mut(|slot| {
        let clock = slot.as_mut()?;
        let now = Instant::now();
        clock.report.ns[clock.phase as usize] += (now - clock.last).as_nanos() as u64;
        clock.report.calls[phase as usize] += u64::from(count);
        clock.last = now;
        Some(std::mem::replace(&mut clock.phase, phase))
    })
}

pub struct Scope(Option<Phase>);

impl Drop for Scope {
    fn drop(&mut self) {
        if let Some(previous) = self.0 {
            switch(previous, false);
        }
    }
}

pub fn enter(phase: Phase) -> Scope {
    Scope(switch(phase, true))
}

#[inline]
pub fn count(index: usize) {
    CLOCK.with_borrow_mut(|slot| {
        if let Some(clock) = slot {
            clock.report.constraints[index] += 1;
        }
    });
}
