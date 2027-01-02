// Private release build. Record the schedule and time it on different runs.
use std::cell::{Cell, OnceCell, RefCell};
use std::time::Instant;

thread_local! {
    static TRACE: Cell<bool> = const {Cell::new(false)};
    static INNER: Cell<bool> = const { Cell::new(false) };
    static ACTIVE: Cell<bool> = const {Cell::new(false)};
    static TIMES: RefCell<Vec<Sample>> = const {RefCell::new(Vec::new())};
}

pub fn begin(trace: bool) {
    TRACE.set(trace);
    TIMES.with_borrow_mut(|v| {
        v.clear();
        v.reserve(16384);
    });
}

pub fn trace() -> bool {
    TRACE.get() && !INNER.get()
}

// First use of a standard interface can itself invoke Driver::solve_with.
// Attribute all its work and OnceCell reads to the enclosing collection.
pub struct Group(bool);
pub fn enter() -> Group {
    let nested = ACTIVE.get() && trace();
    if nested {
        eprintln!("inner");
        INNER.set(true);
    }
    Group(nested)
}
impl Drop for Group {
    fn drop(&mut self) {
        if self.0 {
            INNER.set(false);
        }
    }
}

pub fn finish() {
    assert!(!ACTIVE.get());
    TRACE.set(false);
    TIMES.with_borrow(|v| {
        for s in v {
            eprintln!("time {} {} {} {}", s.first, s.len, s.exported, s.nanos);
        }
    });
}

#[repr(transparent)]
pub struct Slot<T>(OnceCell<T>);

impl<T> Default for Slot<T> {
    fn default() -> Self {
        Self(OnceCell::new())
    }
}

impl<T> Slot<T> {
    pub fn set(&self, value: T) -> Result<(), T> {
        self.0.set(value)
    }

    pub fn get(&self) -> Option<&T> {
        let value = self.0.get();
        if ACTIVE.get() && TRACE.get() {
            eprintln!("read {self:p} {}", value.is_some() as u8);
        }
        value
    }
}

struct Sample {
    first: usize,
    len: usize,
    exported: u8,
    nanos: u128,
}

// Only the collection interval belongs to a candidate worker.
// Publication, enclosing dispatch and restoration stay on the main thread.
pub fn collect<T, E>(
    first: usize,
    len: usize,
    f: impl FnOnce() -> Option<Result<T, E>>,
) -> Option<Result<T, E>> {
    if ACTIVE.replace(true) {
        return f();
    }
    if trace() {
        eprintln!("collect");
        let result = f();
        ACTIVE.set(false);
        eprintln!("end {}", matches!(result, Some(Ok(_))) as u8);
        result
    } else {
        let start = Instant::now();
        let result = f();
        let nanos = start.elapsed().as_nanos();
        ACTIVE.set(false);
        TIMES.with_borrow_mut(|v| {
            v.push(Sample {
                first,
                len,
                exported: matches!(result, Some(Ok(_))) as u8,
                nanos,
            })
        });
        result
    }
}
