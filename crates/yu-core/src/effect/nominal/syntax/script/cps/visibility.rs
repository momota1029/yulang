//! A higher-order parameter crosses the caller's boundary backwards,
//! a returned callable crosses forwards. A continuation may restore just
//! part of this path, so only a matching live activation can deny a send.
use std::{collections::BTreeMap, ops::Range};

#[derive(Clone, Copy, Eq, PartialEq)]
pub enum Crossing {
    Guard(usize),
    Release(usize),
}

impl Crossing {
    pub fn inverse(self) -> Self {
        match self {
            Self::Guard(id) => Self::Release(id),
            Self::Release(id) => Self::Guard(id),
        }
    }
}

// Positions are numbers in the subsequence of eligible handlers, in
// lookup order. Keep closed intervals only if they contain a candidate.
#[derive(Default)]
struct Balance {
    weight: i128,
    start: usize,
    closed: Vec<Range<usize>>,
}

struct Candidate {
    frame: usize,
    blocked_until: usize,
}

#[derive(Default)]
pub struct Visibility {
    pending: BTreeMap<usize, Balance>,
    candidates: Vec<Candidate>,
    fallback: Option<usize>,
    dominated: bool,
}

impl Visibility {
    // A balanced path may still have an earlier candidate inside a
    // closed interval. End the scan only after those owners are known.
    pub fn offer(&mut self, frame: usize) -> bool {
        if self.pending.is_empty() {
            self.fallback = Some(frame);
            return true;
        }
        // Until some nonzero interval ends, a later handler can only
        // be hidden by a superset of the preceding handler's owners.
        if self.dominated {
            return false;
        }
        self.dominated = true;
        self.candidates.push(Candidate {
            frame,
            blocked_until: 0,
        });
        false
    }

    pub fn cross(&mut self, edge: Crossing) {
        self.visit(edge, false)
    }

    // In a source call the consumer can install a handler for its
    // own actual. In lookup order Release ... Guard crosses back out
    // of that consumer. Its enclosed handlers are outside the receiving
    // parameter's protection. The converse order still closes a denied
    // interval. Unpaired coordinates stay pending until activation.
    pub(super) fn callback(&mut self, edge: Crossing) {
        self.visit(edge, true)
    }

    fn visit(&mut self, edge: Crossing, callback: bool) {
        let (id, delta) = match edge {
            Crossing::Guard(id) => (id, 1),
            Crossing::Release(id) => (id, -1),
        };
        let b = self.pending.entry(id).or_default();
        let now = self.candidates.len();
        if b.weight == 0 {
            b.start = now;
        }
        b.weight += delta;
        if b.weight == 0 {
            if (!callback || delta < 0) && b.start < now {
                self.dominated = false;
                b.closed.push(b.start..now);
            } else if b.closed.is_empty() {
                self.pending.remove(&id);
            }
        }
    }

    // Each live activation closes only its own history. Mark the first
    // candidate of each interval, even when many intervals overlap.
    pub fn activate(&mut self, id: usize) {
        let Some(b) = self.pending.remove(&id) else {
            return;
        };
        if b.weight != 0 {
            let end = self.candidates.len();
            if let Some(c) = self.candidates.get_mut(b.start) {
                self.dominated = false;
                c.blocked_until = end;
            }
        }
        for range in b.closed {
            let c = &mut self.candidates[range.start];
            c.blocked_until = c.blocked_until.max(range.end);
        }
    }

    #[doc(hidden)]
    pub fn retained(&self) -> usize {
        self.candidates.len()
    }

    pub fn select(self) -> Option<usize> {
        let mut end = 0;
        for (i, c) in self.candidates.iter().enumerate() {
            end = end.max(c.blocked_until);
            if i >= end {
                return Some(c.frame);
            }
        }
        self.fallback
    }
}

#[cfg(test)]
mod tests {
    use super::{Crossing::*, Visibility};

    #[test]
    fn callback_intervals_respect_the_owner_and_direction() {
        for (first, last, expected) in [
            (Release(7), Guard(7), 10),
            (Guard(7), Release(7), 20),
            (Release(7), Guard(8), 20),
            (Guard(7), Release(8), 20),
        ] {
            let mut search = Visibility::default();
            search.callback(first);
            assert!(!search.offer(10));
            search.callback(last);
            search.activate(7);
            search.activate(8);
            assert!(search.offer(20));
            assert_eq!(search.select(), Some(expected));
        }
    }
}
