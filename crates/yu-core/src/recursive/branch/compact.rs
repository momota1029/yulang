//! Lean's emit discards the continuation of an explicit abort. Delay that
//! cut until after computing masks for both arms of the surrounding tests.
//! A call to a function returning never is still an ordinary call here.
use super::{Instruction as I, image::Body};

#[derive(Default)]
pub(super) struct Cuts {
    boundary: Vec<usize>,
    relocated: Vec<usize>,
}

impl Cuts {
    pub(super) fn prune(&mut self, body: &mut Body) {
        self.relocated.clear();
        self.boundary.clear();
        let mut live = true;
        let mut calls = 0;
        let mut next = 0;
        body.code.retain_mut(|op| {
            let pc = self.relocated.len();
            self.relocated.push(next);
            // A dead arm ends at its own unconditional jump or join. A test
            // skipped entirely by a previous stop cannot reopen the region.
            while self.boundary.last() == Some(&pc) {
                self.boundary.pop();
                live = true;
            }
            if !live && !matches!(op, I::Return) {
                return false;
            }
            match op {
                I::JumpUnless(alt) => self.boundary.push(*alt - 1),
                I::Jump(end) => self.boundary.push(*end),
                I::Stop => live = false,
                I::Invoke(slot) => {
                    if calls != *slot {
                        for entry in body.entries.iter_mut().flatten() {
                            entry.calls[calls] = entry.calls[*slot];
                        }
                        *slot = calls;
                    }
                    calls += 1;
                }
                _ => {}
            }
            next += 1;
            true
        });
        if next == self.relocated.len() {
            return;
        }
        for op in &mut body.code {
            if let I::JumpUnless(pc) | I::Jump(pc) = op {
                *pc = self.relocated[*pc];
            }
        }
        for e in body.entries.iter_mut().flatten() {
            e.calls.truncate(calls);
        }
    }
}
