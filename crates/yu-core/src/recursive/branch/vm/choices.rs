//! §5.9. True runs first. Only a pending false branch needs a frame.
//! The undo table is empty for ordinary list and range choices. An
//! enclosing loop can revisit earlier slots while a choice is pending.
use super::{Slot, Value, handlers::Alternative};
use std::collections::HashMap;

#[derive(Default)]
pub(super) struct Choices {
    pub(super) watch: super::handlers::Watch,
    pending: Vec<Frame>,
    // A detached resume may jump backwards into an older code region.
    // Lexical PCs are comparable only within one invocation.
    boundaries: Vec<Boundary>,
    calls: usize,
}

#[derive(Clone)]
struct Boundary {
    floor: usize,
    call: bool,
}

#[derive(Clone)]
struct Frame {
    start: usize,
    end: usize,
    first: usize,
    answer: usize,
    stop: bool,
    resume: usize,
    handlers: Alternative,
    saved: HashMap<usize, Slot>,
    // Envelope of all prefixes through this frame. Writes outside it
    // skip the search even with many choices at the same loop site.
    covered: std::ops::Range<usize>,
}

impl Choices {
    /// Sibling server events have independent register files. No watch
    /// may ever be cloned into a different register file.
    pub(super) fn fork(&mut self, cells: &[Slot]) -> Self {
        self.watch.freeze(cells);
        Self {
            watch: Default::default(),
            pending: self.pending.clone(),
            boundaries: self.boundaries.clone(),
            calls: self.calls,
        }
    }

    /// Keep the caller's pending junction alternatives in place. Choices
    /// above a delimiter travel with the suspended computation.
    pub fn cut(&mut self, start: usize, detached: usize) -> Option<Self> {
        let split = self.boundaries.len().checked_sub(detached)?;
        let mut boundaries = self.boundaries.split_off(split);
        let mut i = boundaries.first().map_or(self.pending.len(), |b| b.floor);
        while i > self.floor() && self.pending[i - 1].start > start {
            i -= 1;
        }
        let mut calls = 0;
        for b in &mut boundaries {
            b.floor -= i;
            calls += usize::from(b.call);
        }
        self.calls -= calls;
        Some(Self {
            calls,
            watch: Default::default(),
            pending: self.pending.split_off(i),
            boundaries,
        })
    }

    fn floor(&self) -> usize {
        self.boundaries.last().map_or(0, |b| b.floor)
    }

    // Suspension transfers the dynamic call depth along with its
    // pending branches. An escaped resumption itself is not a call.
    pub fn calls(&self) -> usize {
        self.calls
    }

    pub fn enter(&mut self, call: bool) {
        self.calls += usize::from(call);
        self.boundaries.push(Boundary {
            floor: self.pending.len(),
            call,
        });
    }

    pub fn leave(&mut self) -> Option<()> {
        let b = self.boundaries.pop()?;
        self.calls -= usize::from(b.call);
        self.pending.truncate(b.floor);
        Some(())
    }

    pub fn restore(&mut self, inside: &Self) {
        let base = self.pending.len();
        self.calls += inside.calls;
        self.boundaries
            .extend(inside.boundaries.iter().map(|b| Boundary {
                floor: base + b.floor,
                call: b.call,
            }));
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
        test: std::ops::Range<usize>,
        first: usize,
        answer: usize,
        stop: bool,
        resume: usize,
        handlers: Alternative,
    ) {
        let covered = match self.pending.last() {
            Some(f) => f.covered.start.min(first)..f.covered.end.max(answer),
            None => first..answer,
        };
        self.pending.push(Frame {
            covered,
            start: test.start,
            end: test.end,
            first,
            answer,
            stop,
            resume,
            handlers,
            saved: HashMap::new(),
        });
    }

    pub(super) fn has_pending(&self) -> bool {
        !self.pending.is_empty()
    }

    /// Ordinary writes preserve both suspended actions and choice points.
    /// Bulk transfers use before_writes instead.
    #[inline]
    pub(super) fn destination<'a>(
        &mut self,
        cells: &'a mut [Slot],
        i: usize,
    ) -> Option<&'a mut Slot> {
        self.before_write(cells, i)?;
        cells.get_mut(i)
    }

    #[inline]
    pub(super) fn before_write(&mut self, cells: &[Slot], i: usize) -> Option<()> {
        self.watch.before_write(cells, i);
        let old = cells.get(i)?;
        if !self.pending.is_empty() {
            self.save(i, old);
        }
        Some(())
    }

    // DeferredRegisters.transfer_exact. Recording the old value cannot
    // change either live operand. Even a self-copy is a logged write.
    #[inline]
    pub(super) fn transfer(&mut self, cells: &mut [Slot], src: usize, dst: usize) -> Option<()> {
        cells.get(src)?;
        self.before_write(cells, dst)?;
        if src != dst {
            let [from, to] = cells.get_disjoint_mut([src, dst]).ok()?;
            // Only an untagged source may reuse the destination's integer digits.
            match from {
                Slot::Atom(a) if a.tag.is_none() => to.copy_scalar(&a.value),
                _ => *to = from.clone(),
            }
        }
        Some(())
    }

    /// Validate the destination window, but let the watch see *all*
    /// registers. A conflicting parked capture can extend past its end.
    #[inline]
    pub(super) fn write_prefix<'a>(
        &mut self,
        cells: &'a mut [Slot],
        range: std::ops::Range<usize>,
    ) -> Option<&'a mut [Slot]> {
        cells.get(range.clone())?;
        let end = range.end;
        self.before_writes(cells, range);
        Some(&mut cells[..end])
    }

    /// A full range is overwritten without intervening requests. Inspect
    /// the old register file before changing even the first output.
    pub(super) fn before_writes(&mut self, cells: &[Slot], range: std::ops::Range<usize>) {
        self.watch.before_range(cells, range.clone());
        if let Some(frame) = self.pending.last() {
            let start = range.start.max(frame.covered.start);
            let end = range.end.min(frame.covered.end);
            if start < end {
                for (offset, cell) in cells[start..end].iter().enumerate() {
                    self.save(start + offset, cell);
                }
            }
        }
    }

    // First write wins (Fresh.Condition.Backup.snapshot). A cell owned
    // by a surrounding handler remains shared across these resumptions.
    fn save(&mut self, i: usize, slot: &Slot) {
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
    pub fn resolve(
        &mut self,
        end: usize,
        bit: bool,
        cells: &mut [Slot],
    ) -> Option<(usize, Alternative)> {
        while self.pending.len() > self.floor() && self.pending.last().is_some_and(|f| f.end == end)
        {
            let frame = self.pending.pop().unwrap();
            for (i, old) in frame.saved {
                // Undo is a write to the register file, but must not
                // enter a second choice's undo log.
                self.watch.before_write(cells, i);
                cells[i] = old;
            }
            if bit != frame.stop {
                *self.destination(cells, frame.answer)? = Slot::scalar(Value::Bit(false));
                return Some((frame.resume, frame.handlers));
            }
        }
        None
    }

    // The first instruction belongs to a fresh evaluation. In particular,
    // redo can jump to exactly that address. The final Resolve still
    // belongs to the current evaluation.
    #[inline]
    pub fn jump(&mut self, target: usize) {
        while self
            .pending
            .last()
            .is_some_and(|f| target <= f.start || target > f.end)
            && self.pending.len() > self.floor()
        {
            self.pending.pop();
        }
    }
}
