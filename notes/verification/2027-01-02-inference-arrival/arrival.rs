// Inside rows::graph::arrival in the observation build. Branch and mask
// are taken from the earlier supply probe. Forks retain existing births.
use std::cell::RefCell;
use std::fmt::Write;

#[derive(Default)]
struct State {
    owner: usize,
    phase: Phase,
    returns: usize,
    alignments: usize,
}
#[derive(Default, PartialEq)]
enum Phase {
    #[default]
    Header,
    Body,
    Collected,
    First,
    Upper,
    Done,
}

thread_local! {
    static ACTIVE: RefCell<Vec<State>> = const { RefCell::new(Vec::new()) };
}
fn current(f: impl FnOnce(&mut State)) {
    ACTIVE.with_borrow_mut(|stack| {
        if let Some(s) = stack.last_mut() {
            f(s);
        }
    });
}

struct EndComponent;
impl Drop for EndComponent {
    fn drop(&mut self) {
        ACTIVE.with_borrow_mut(|stack| stack.pop().unwrap());
        eprintln!("end");
    }
}
struct EndSolve(bool);
impl Drop for EndSolve {
    fn drop(&mut self) {
        if self.0 {
            current(|ctx| ctx.phase = Phase::Done);
            eprintln!("solved");
        }
    }
}

impl Graph {
    pub(in super::super) fn arrival_component(&self) -> impl Drop + use<> {
        ACTIVE.with_borrow_mut(|stack| stack.push(State::default()));
        eprintln!("component");
        EndComponent
    }

    pub(in super::super) fn arrival_body(&self) {
        current(|s| {
            s.owner = self.audit.family;
            s.phase = Phase::Body;
            self.arrival_image("start");
        });
    }

    pub(in super::super) fn arrival_return(&self) {
        current(|s| {
            if s.phase == Phase::Body {
                s.returns += 1;
                if matches!(s.returns, 1 | 4 | 16 | 64 | 256) {
                    if s.owner == self.audit.family {
                        self.arrival_image(&format!("e{}", s.returns));
                    } else {
                        eprintln!("foreign {}", s.returns);
                    }
                }
            }
        });
    }

    pub(super) fn arrival_edge(&self, a: Id, b: Id) {
        current(|s| {
            if s.phase == Phase::Body && s.owner == self.audit.family {
                eprintln!(
                    "flow {} {} {}",
                    self.audit.branch, self.audit.tags[a], self.audit.tags[b]
                );
            }
        });
    }

    pub(in super::super) fn arrival_collected(&self) {
        current(|s| {
            s.phase = Phase::Collected;
            self.arrival_image("body");
        });
    }

    pub(in super::super) fn arrival_leave(&self) {
        current(|s| s.phase = Phase::Done);
    }

    pub(in super::super) fn arrival_solve(&self) -> impl Drop + use<> {
        let mut entered = false;
        current(|s| {
            if s.phase == Phase::Collected {
                s.phase = Phase::First;
                entered = true;
                self.arrival_image("solve");
            }
        });
        EndSolve(entered)
    }

    pub(super) fn arrival_align(&self) {
        current(|s| {
            if s.phase == Phase::First {
                s.alignments += 1;
                if s.alignments == 1 {
                    self.arrival_image("align");
                }
            }
        });
    }

    pub(super) fn arrival_upper(&self) {
        current(|s| {
            if s.phase == Phase::First {
                s.phase = Phase::Upper;
                self.arrival_image("upper");
            }
        });
    }

    pub(super) fn arrival_send(&self, i: Id, j: Id, changed: bool) {
        current(|s| {
            if s.phase == Phase::Upper {
                eprintln!(
                    "visit {} {} {}",
                    self.audit.tags[j], self.audit.tags[i], changed as u8
                );
            }
        });
    }

    pub(super) fn arrival_result(&self) {
        current(|s| {
            if s.phase == Phase::Upper {
                self.arrival_image("result");
                s.phase = Phase::Done;
            }
        });
    }

    fn arrival_image(&self, name: &str) {
        let mut record = format!(
            "image {name} {} {} {} {} {}",
            self.audit.family,
            self.audit.branch,
            self.probing as u8,
            self.ports.len(),
            self.pending.len()
        );
        for (i, p) in self.ports.iter().enumerate() {
            let flags = (p.arrow.is_some() as u8)
                | ((p.item.is_some() as u8) << 1)
                | ((p.has_product() as u8) << 2)
                | ((p.has_variant() as u8) << 3)
                | ((p.top() as u8) << 4);
            write!(
                record,
                " {} {} {} {}",
                self.audit.tags[i],
                mask(p.lower),
                p.upper.map_or(0, |b| mask(b) + 1),
                flags
            )
            .unwrap();
        }
        for &(a, b) in &self.pending {
            write!(record, " {} {}", self.audit.tags[a], self.audit.tags[b]).unwrap();
        }
        for i in 0..self.ports.len() {
            for &j in &self.before[i] {
                write!(record, " {} {}", self.audit.tags[j], self.audit.tags[i]).unwrap();
            }
        }
        eprintln!("{record}");
    }
}

impl Branch {
    pub(super) fn arrival_dequeue(&self, a: Id, b: Id, scalar: bool) {
        current(|s| {
            if s.phase == Phase::First {
                eprintln!(
                    "pop {} {} {} {} {}",
                    s.alignments, self.branch, scalar as u8, self.tags[a], self.tags[b]
                );
            }
        });
    }
}
