// Linked only into the disposable archive. Single-thread checks only.
use std::cell::{Cell, RefCell};

thread_local! {
    static MODE: Cell<u8> = const { Cell::new(0) };
    static CLOCK: Cell<fn() -> u64> = const { Cell::new(|| 0) };
    static LOG: RefCell<Vec<(&'static str, usize, u64)>> = const { RefCell::new(Vec::new()) };
    static NEXT: Cell<usize> = const { Cell::new(0) };
}

#[derive(Clone)]
pub(crate) struct Family(pub usize);
impl Default for Family {
    fn default() -> Self {
        NEXT.set(NEXT.get()+1);
        Self(NEXT.get())
    }
}

pub fn reset(detail: bool, clock: fn() -> u64) {
    LOG.with_borrow_mut(|v| {v.clear(); v.reserve(160000);});
    CLOCK.set(clock);
    MODE.set(if detail { 1 } else { 2 });
}

pub(crate) fn detail() -> bool { MODE.get() == 1 }

pub(crate) struct Guard(usize);
pub(crate) fn enter(name: &'static str, ports: usize) -> Guard {
    if detail() { eprintln!("IN {name} {ports}"); }
    if MODE.get() != 2 {return Guard(usize::MAX);}
    LOG.with_borrow_mut(|v| {
        let index = v.len();
        v.push((name, ports, CLOCK.get()()));
        Guard(index)
    })
}
impl Drop for Guard {
    fn drop(&mut self) {
        if detail() { eprintln!("OUT"); }
        if self.0 == usize::MAX {return}
        let end = CLOCK.get()();
        LOG.with_borrow_mut(|v| v[self.0].2 = end - v[self.0].2);
    }
}

pub fn emit() {
    MODE.set(0);
    LOG.with_borrow(|v| {
        for &(name,n,elapsed) in v {
            eprintln!("NS {name} {n} {elapsed}");
        }
    });
}
