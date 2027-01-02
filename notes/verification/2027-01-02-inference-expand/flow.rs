//! Instrument only the disposable experiment. The gate never runs on a VM path.
use super::*;
use std::{cell::RefCell, time::Instant};
thread_local! {
    static MODE:u8=match std::env::var("YU_TRIAL").as_deref() {
        Ok("on")=>1, Ok("audit")=>2, Ok("cut")=>3, _=>0
    };
    static LOG:u8=match std::env::var("YU_FLOW_LOG").as_deref() {
        Ok("clock")=>2,Ok("count")=>1,_=>0
    };
    static METER:RefCell<Meter>=RefCell::default();
}

pub(super) fn mode() -> u8 {
    MODE.with(|x| *x)
}

pub(super) fn stock(root: &Node) -> Option<[Node; 2]> {
    let text = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../lib/std/control/flow.yu"
    ));
    if root.text().to_string() != text {
        return None;
    }
    root.descendants()
        .filter(|n| n.kind() == K::CatchExpression)
        .collect::<Vec<_>>()
        .try_into()
        .ok()
}

#[derive(Default)]
struct Meter {
    active: Option<(usize, Instant)>,
    ns: [u64; 5],
    calls: [usize; 5],
    outcomes: [[usize; 6]; 2],
}
impl Meter {
    fn pause(&mut self) -> Option<usize> {
        let (i, start) = self.active.take()?;
        self.ns[i] += start.elapsed().as_nanos() as u64;
        Some(i)
    }
}

pub(super) struct Guard(Option<usize>);
impl Drop for Guard {
    fn drop(&mut self) {
        METER.with_borrow_mut(|m| {
            m.pause();
            m.active = self.0.map(|i| (i, Instant::now()));
        })
    }
}
pub(super) fn enter(f: impl FnOnce() -> Option<usize>) -> Option<Guard> {
    if LOG.with(|v| *v) != 2 {
        return None;
    }
    let index = f()?;
    METER.with_borrow_mut(|m| {
        let old = m.pause();
        m.calls[index] += 1;
        m.active = Some((index, Instant::now()));
        Some(Guard(old))
    })
}

pub(super) fn record(which: usize, why: usize) {
    if LOG.with(|v| *v) != 0 {
        METER.with_borrow_mut(|m| m.outcomes[which][why] += 1)
    }
}

pub(super) fn reset() {
    if LOG.with(|v| *v) != 0 {
        METER.set(Meter::default())
    }
}
pub(super) fn flush() {
    if LOG.with(|v| *v) != 0 {
        METER.with_borrow(|m| {
            assert!(m.active.is_none());
            eprintln!(
                "flow {:?} {:?} {:?} {:?}",
                m.calls, m.ns, m.outcomes[0], m.outcomes[1]
            );
        })
    }
}
