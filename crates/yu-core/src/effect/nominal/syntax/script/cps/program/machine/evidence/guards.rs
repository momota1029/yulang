//! Try only the prefix before the first matching installation. No
//! interval closed here can contain an eligible candidate. If every
//! guard encountered was cancelled, the first installation wins.
use super::*;
use arrayvec::ArrayVec;

#[cfg(test)]
mod tests;

#[derive(Default)]
struct Pending(ArrayVec<usize, 16>);

impl Pending {
    fn cross(&mut self, edge: Crossing, n: usize, stride: usize) -> bool {
        let Crossing::Guard(first) = edge else {
            return false;
        };
        if n > self.0.remaining_capacity() {
            return false;
        }
        // The same progression as Transport::at, already checked at
        // construction. No expansion of an arbitrarily long history.
        for j in 0..n {
            self.0.push(first + j * stride);
        }
        true
    }

    fn activate(&mut self, first: usize, n: usize) {
        // VisibleGuards.covered. Retaining a buried owner can make
        // us retry the signed scan, but can never hide a live guard.
        let owners = first..first + n;
        while self.0.last().is_some_and(|id| owners.contains(id)) {
            self.0.pop();
        }
    }
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    // Caller obtained nearest from the live column for this key.
    // With a release, a deeper candidate or a large guard set, use
    // the entire original path, including the part just inspected.
    pub(super) fn restricted(&self, key: usize, nearest: usize) -> Option<usize> {
        let mut guards = Pending::default();
        let parent = self.p.parents[key];
        let path = &self.marks[nearest + 1..];
        for (i, &mark) in path.iter().enumerate().rev() {
            match mark {
                Mark::Activate(first, n) => guards.activate(first, n),
                Mark::Cross(t, n, stride) if !self.p.permissions[t.grant].allows(parent) => {
                    // One covering activation immediately below a run
                    // closes every guard before any handler can see it.
                    // Still visit that activation for earlier guards.
                    if i > 0
                        && let Mark::Activate(start, count) = path[i - 1]
                        && t.covered(n, stride, start, count)
                    {
                        continue;
                    }
                    if !guards.cross(t.edge, n, stride) {
                        return self.scan(key, self.marks.len());
                    }
                }
                _ => (),
            }
        }
        if guards.0.is_empty() {
            Some(nearest)
        } else {
            self.scan(key, self.marks.len())
        }
    }
}
