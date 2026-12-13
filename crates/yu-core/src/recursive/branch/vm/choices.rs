//! §5.9. True runs first. Only a pending false branch needs a frame.
//! The undo table is empty for ordinary list and range choices. An
//! enclosing loop can revisit earlier slots while a choice is pending.
use super::{Slot, Value};
use std::collections::HashMap;

#[derive(Default, Clone)]
pub(super) struct Choices {
    pending: Vec<Frame>,
    // A detached resume may jump backwards into an older code region.
    // Lexical PCs are comparable only within one invocation.
    boundaries: Vec<usize>,
}

#[derive(Clone)]
struct Frame {
    start: usize,
    end: usize,
    first: usize,
    answer: usize,
    stop: bool,
    resume: usize,
    saved: HashMap<usize, Slot>,
    // Envelope of all prefixes through this frame. Writes outside it
    // skip the search even with many choices at the same loop site.
    covered: std::ops::Range<usize>,
}

impl Choices {
    /// Keep the caller's pending junction alternatives in place. Choices
    /// above a delimiter travel with the suspended computation.
    pub fn cut(&mut self, start: usize, detached: usize) -> Option<Self> {
        let split = self.boundaries.len().checked_sub(detached)?;
        let mut boundaries = self.boundaries.split_off(split);
        let mut i = boundaries.first().copied().unwrap_or(self.pending.len());
        while i > self.floor() && self.pending[i - 1].start > start {
            i -= 1;
        }
        for b in &mut boundaries {
            *b -= i;
        }
        Some(Self {
            pending: self.pending.split_off(i),
            boundaries,
        })
    }

    fn floor(&self) -> usize {
        self.boundaries.last().copied().unwrap_or(0)
    }

    pub fn enter(&mut self) {
        self.boundaries.push(self.pending.len());
    }

    pub fn leave(&mut self) -> Option<()> {
        self.pending.truncate(self.boundaries.pop()?);
        Some(())
    }

    pub fn restore(&mut self, inside: &Self) {
        let base = self.pending.len();
        self.boundaries
            .extend(inside.boundaries.iter().map(|offset| base + offset));
        for pending in &inside.pending {
            let mut frame = pending.clone();
            frame.covered = match self.pending.last() {
                Some(f) => f.covered.start.min(frame.first)..f.covered.end.max(frame.answer),
                None => frame.first..frame.answer,
            };
            self.pending.push(frame);
        }
    }

    pub fn offer(
        &mut self,
        start: usize,
        end: usize,
        first: usize,
        answer: usize,
        stop: bool,
        resume: usize,
    ) {
        let covered = match self.pending.last() {
            Some(f) => f.covered.start.min(first)..f.covered.end.max(answer),
            None => first..answer,
        };
        self.pending.push(Frame {
            covered,
            start,
            end,
            first,
            answer,
            stop,
            resume,
            saved: HashMap::new(),
        });
    }

    // First write wins (Fresh.Condition.Backup.snapshot). A cell owned
    // by a surrounding handler remains shared across these resumptions.
    pub fn save(&mut self, i: usize, slot: &Slot) {
        if self.pending.last().is_none_or(|f| !f.covered.contains(&i)) {
            return;
        }
        if let Some(frame) = self
            .pending
            .iter_mut()
            .rev()
            .find(|frame| frame.first <= i && i < frame.answer)
        {
            frame.saved.entry(i).or_insert_with(|| slot.clone());
        }
    }

    // Fresh.Condition.Stack.resolve. A second answer consumes the frame,
    // so the result of that branch goes directly to its parent.
    pub fn resolve(&mut self, end: usize, bit: bool, cells: &mut [Slot]) -> Option<usize> {
        while self.pending.len() > self.floor() && self.pending.last().is_some_and(|f| f.end == end)
        {
            let frame = self.pending.pop().unwrap();
            for (i, old) in frame.saved {
                cells[i] = old;
            }
            if bit != frame.stop {
                self.save(frame.answer, &cells[frame.answer]);
                cells[frame.answer] = Slot::scalar(Value::Bit(false));
                return Some(frame.resume);
            }
        }
        None
    }

    // The first instruction belongs to a fresh evaluation. In particular,
    // redo can jump to exactly that address. The final Resolve still
    // belongs to the current evaluation.
    pub fn jump(&mut self, target: usize) {
        while self.pending.len() > self.floor()
            && self
                .pending
                .last()
                .is_some_and(|f| target <= f.start || target > f.end)
        {
            self.pending.pop();
        }
    }
}
