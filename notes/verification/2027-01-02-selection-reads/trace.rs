// Each newly written field gets a distinct origin. Propagate it through
// captures and restores, never across an in-place overwrite.
struct Origin(usize, bool);

#[derive(Default)]
struct Access {
    pc: usize,
    first: usize,
    width: usize,
    field: usize,
    kind: usize,
    parent: usize,
    reads: usize,
    forwarded: usize,
    cloned: bool,
    saved: bool,
    restored: bool,
    used: bool,
}

thread_local! {
    static SITE: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static ACCESSES: std::cell::RefCell<(usize, Vec<Access>)> = Default::default();
}

impl Origin {
    fn event(&self, note: impl FnOnce(&mut Access)) {
        if self.0 != 0 {
            ACCESSES.with_borrow_mut(|(past, events)| {
                if self.0 > *past {
                    note(&mut events[self.0 - 1 - *past]);
                }
            });
        }
    }

    fn read(&self) {
        self.event(|e| {
            e.reads += 1;
            e.restored |= self.1;
        });
    }

    fn new(first: usize, width: usize, field: usize, kind: usize, parent: usize) -> Self {
        ACCESSES.with_borrow_mut(|(past, events)| {
            let parent = parent.saturating_sub(*past);
            if parent > 0 {
                events[parent - 1].forwarded += 1;
            }
            events.push(Access {
                pc: SITE.get(),
                first,
                width,
                field,
                kind,
                parent,
                ..Access::default()
            });
            Origin(*past + events.len(), false)
        })
    }
}

impl Clone for Origin {
    fn clone(&self) -> Self {
        self.event(|e| e.cloned = true);
        Self(self.0, self.1)
    }
}

impl Slot {
    fn saved(&self) -> Self {
        let mut saved = self.clone();
        if let Slot::Atom(atom) = &mut saved {
            atom.origin.event(|e| e.saved = true);
            atom.origin.1 = true;
        }
        saved
    }
}

struct Finish;

impl Drop for Finish {
    fn drop(&mut self) {
        ACCESSES.with_borrow_mut(|(past, events)| {
            use std::collections::BTreeMap;
            let mut sites = BTreeMap::new();
            for i in (0..events.len()).rev() {
                let e = &mut events[i];
                assert!(e.reads >= e.forwarded);
                e.used |= e.reads > e.forwarded || e.cloned;
                let p = e.parent;
                if e.used && p != 0 {
                    events[p - 1].used = true;
                }
            }
            for e in events.iter() {
                let from = if e.parent > 0 {
                    events[e.parent - 1].pc + 1
                } else {
                    0
                };
                let key = (e.pc, e.first, e.width, e.field, e.kind, from);
                let row = sites.entry(key).or_insert([0usize; 9]);
                let hits = [
                    true,
                    e.reads > 0,
                    e.forwarded > 0,
                    e.reads > e.forwarded,
                    e.cloned,
                    e.saved,
                    e.restored,
                    e.reads == 0 && !e.cloned,
                    !e.used,
                ];
                for (sum, hit) in row.iter_mut().zip(hits) {
                    *sum += usize::from(hit);
                }
            }
            for ((pc, first, width, field, kind, from), row) in sites {
                eprintln!("site {pc} {first} {width} {field} {kind} {from} {row:?}");
            }
            *past += events.len();
            events.clear();
        });
    }
}
