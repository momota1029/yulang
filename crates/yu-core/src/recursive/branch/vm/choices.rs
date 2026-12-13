//! §5.9. True runs first. Only a pending false branch needs a frame.
//! The undo table is empty for ordinary list and range choices. An
//! enclosing loop can revisit earlier slots while a choice is pending.
use super::{Slot, Value};
use std::collections::HashMap;

#[derive(Default, Clone)]
pub(super) struct Choices(Vec<Frame>);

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
    pub fn cut(&mut self, start: usize) -> Self {
        let mut i = self.0.len();
        while i > 0 && self.0[i - 1].start > start {
            i -= 1;
        }
        Self(self.0.split_off(i))
    }

    pub fn restore(&mut self, inside: &Self) {
        for pending in &inside.0 {
            let mut frame = pending.clone();
            frame.covered = match self.0.last() {
                Some(f) => f.covered.start.min(frame.first)..f.covered.end.max(frame.answer),
                None => frame.first..frame.answer,
            };
            self.0.push(frame);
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
        let covered = match self.0.last() {
            Some(f) => f.covered.start.min(first)..f.covered.end.max(answer),
            None => first..answer,
        };
        self.0.push(Frame {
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
        if self.0.last().is_none_or(|f| !f.covered.contains(&i)) {
            return;
        }
        if let Some(frame) = self
            .0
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
        while self.0.last().is_some_and(|f| f.end == end) {
            let frame = self.0.pop().unwrap();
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
        while self
            .0
            .last()
            .is_some_and(|f| target <= f.start || target > f.end)
        {
            self.0.pop();
        }
    }
}
