//! Exclusive time on the driver thread. No dynamic allocation on a transition.
use std::cell::{Cell, RefCell};
use std::time::Instant;

macro_rules! axis {
    ($name:ident, $($item:ident),+) => {
        #[derive(Debug, Copy, Clone, PartialEq, Eq)]
        pub(crate) enum $name { $($item),+ }
        impl $name {
            const ALL: &[Self] = &[$(Self::$item),+];
        }
    };
}
axis!(
    Zone, Outer, Surface, Link, Prepare, Headers, Statements, Inspection, Binding, Expression, Cut,
    Tail, Methods, Ports, Final, Report, Branch, Publish, Release
);
axis!(
    Task, Other, Schedule, Index, Prefix, Compare, Guard, Restore, Record, First, Hole, Refused,
    Regular, Store
);
axis!(
    Part, Other, Head, Body, Select, Defaults, Inner, Export, Open, Close, Expand, Local
);

const N: usize = Zone::ALL.len() * Task::ALL.len() * Part::ALL.len();
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
struct Key(Zone, Task, Part);
const OUTER: Key = Key(Zone::Outer, Task::Other, Part::Other);
impl Key {
    fn index(self) -> usize {
        (self.0 as usize * Task::ALL.len() + self.1 as usize) * Part::ALL.len() + self.2 as usize
    }
}

struct Trace {
    start: Instant,
    last: Instant,
    key: Key,
    nanos: [u64; N],
    counts: [u32; N],
    holes: [(u64, u64); 8],
}
impl Trace {
    fn switch(&mut self, key: Key, count: bool) -> (Key, Instant) {
        let now = Instant::now();
        let before = self.key;
        self.nanos[before.index()] += now.duration_since(self.last).as_nanos() as u64;
        if count {
            self.counts[key.index()] += 1;
        }
        self.key = key;
        self.last = now;
        (before, now)
    }
}
thread_local! {
    static ON:Cell<bool>=const{Cell::new(false)};
    static STATE:RefCell<Option<Trace>>=const{RefCell::new(None)};
}
pub fn start() {
    assert!(!ON.get());
    STATE.with_borrow_mut(|s| {
        let stamp = Instant::now();
        *s = Some(Trace {
            start: stamp,
            last: stamp,
            key: OUTER,
            nanos: [0; N],
            counts: [0; N],
            holes: [(0, 0); 8],
        });
        let s = s.as_mut().unwrap();
        s.start = Instant::now();
        s.last = s.start;
    });
    ON.set(true);
}
pub fn finish() {
    assert!(ON.replace(false));
    STATE.with_borrow_mut(|s| {
        let s = s.as_mut().unwrap();
        let (k, end) = s.switch(OUTER, false);
        assert_eq!(k, OUTER);
        let elapsed = end.duration_since(s.start).as_nanos() as u64;
        assert_eq!(s.nanos.iter().sum::<u64>(), elapsed);
        eprintln!("wall {elapsed}");
        for &z in Zone::ALL {
            for &t in Task::ALL {
                for &p in Part::ALL {
                    let i = Key(z, t, p).index();
                    if s.counts[i] != 0 || s.nanos[i] != 0 {
                        eprintln!("time {z:?} {t:?} {p:?} {} {}", s.counts[i], s.nanos[i]);
                    }
                }
            }
        }
        for (i, (count, ns)) in s.holes.iter().enumerate() {
            if *count != 0 {
                eprintln!("hole {i} {count} {ns}");
            }
        }
    });
}

pub(crate) struct Scope(Option<(Key, Instant)>);
fn scope(f: impl FnOnce(Key) -> Key) -> Scope {
    Scope(ON.get().then(|| {
        STATE.with_borrow_mut(|s| {
            let s = s.as_mut().unwrap();
            s.switch(f(s.key), true)
        })
    }))
}
pub(crate) fn zone(z: Zone) -> Scope {
    scope(|_| Key(z, Task::Other, Part::Other))
}
pub(crate) fn task(t: Task) -> Scope {
    scope(|k| Key(k.0, t, Part::Other))
}
pub(crate) fn part(p: Part) -> Scope {
    scope(|k| Key(k.0, k.1, p))
}
impl Scope {
    pub(crate) fn outcome(&self, published: bool, missed: bool, waiting: bool) {
        if let Some((_, start)) = self.0 {
            let slot = published as usize + 2 * missed as usize + 4 * waiting as usize;
            let ns = start.elapsed().as_nanos() as u64;
            STATE.with_borrow_mut(|s| {
                let item = &mut s.as_mut().unwrap().holes[slot];
                item.0 += 1;
                item.1 += ns;
            });
        }
    }
}
impl Drop for Scope {
    fn drop(&mut self) {
        if let Some((prior, _)) = self.0 {
            STATE.with_borrow_mut(|s| s.as_mut().unwrap().switch(prior, false));
        }
    }
}
