//! Yulang.DeferredRegisters. The active loan logs first writes. Park one
//! other span until a write would invalidate it. Repeated captures of
//! the same span form a bounded stack of changes between successive shots.
use super::*;
use rustc_hash::FxHashMap;
use std::{cell::OnceCell, rc::Weak};

pub(super) enum Locals {
    Frozen(Body),
    Live(Rc<OnceCell<Snapshot>>),
}

impl Locals {
    pub(super) fn capture(h: &Code, cells: &[Slot], choices: &mut Choices) -> Option<Self> {
        // A late callback creates a second range. Keep the two together.
        if h.limit < h.extent {
            return Some(Self::Frozen(Body::take(h, cells)?));
        }
        let span = h.first..h.body_end;
        cells.get(span.clone())?;
        let saved = Rc::new(OnceCell::new());
        choices.watch.start(cells, span, Rc::downgrade(&saved));
        Some(Self::Live(saved))
    }

    pub(super) fn restore(&self, cells: &mut [Slot], choices: &mut Choices) {
        match self {
            Self::Frozen(body) => body.restore(cells, choices),
            Self::Live(saved) => {
                if saved.get().is_none() {
                    // Even identical writes can populate the junction undo log.
                    // A non-LIFO shot also needs the enclosing loan preserved.
                    let pending = choices.has_pending();
                    let watch = &mut choices.watch;
                    watch.prune();
                    if pending || watch.saved.as_ptr() != Rc::as_ptr(saved) {
                        watch.freeze(cells);
                    }
                }
                if let Some(snapshot) = saved.get() {
                    snapshot.restore(cells, choices);
                } else {
                    let watch = &mut choices.watch;
                    debug_assert!(watch.saved.ptr_eq(&Rc::downgrade(saved)));
                    // Every key is unique. Once restored, live registers
                    // again hold the original values for the next shot.
                    for (i, slot) in watch.take_log() {
                        cells[i] = slot;
                    }
                }
            }
        }
    }
}

/// Weak so a discarded or fully consumed continuation never forces a copy.
/// This belongs to the register file, not to any choice cut out of it.
#[derive(Default)]
pub(in super::super) struct Watch {
    span: Range<usize>,
    // A single bounds check excludes both loans on ordinary writes.
    covered: Range<usize>,
    saved: Weak<OnceCell<Snapshot>>,
    // Keys are VM register indices. DeferredRegisters.replay admits any
    // enumeration of these distinct first writes.
    undo: FxHashMap<usize, Slot>,
    // A mark implies the current log already owns the original value.
    // Missing marks always consult the log, including after a rewind.
    written: Vec<u64>,
    earlier: Vec<Layer>,
    parked: Option<Box<Watch>>,
}

// Each log maps the *next* capture back to this one. Only the top log
// sees new writes. No snapshot holds a reference to a younger capture.
struct Layer {
    saved: Weak<OnceCell<Snapshot>>,
    undo: FxHashMap<usize, Slot>,
}

impl Watch {
    // Expired shots below a live one can retain old values until the next
    // rewind. Limit both deferred work and retained logs per span.
    const MAX_VERSIONS: usize = 32;

    fn start(&mut self, cells: &[Slot], span: Range<usize>, saved: Weak<OnceCell<Snapshot>>) {
        self.prune();
        if self.span == span {
            // Prefer a dense copy for tiny or heavily written windows.
            // Allow four slots of overhead for the log and its keys.
            if self.undo.capacity() + 4 < span.len() && self.earlier.len() + 1 < Self::MAX_VERSIONS
            {
                let undo = self.take_log();
                self.earlier.push(Layer {
                    saved: std::mem::replace(&mut self.saved, saved),
                    undo,
                });
                return;
            }
            self.freeze(cells);
        } else if self.parked.is_some() {
            self.freeze(cells);
        }
        if self.span.is_empty() {
            self.covered = span.clone();
        } else {
            let previous = Box::new(std::mem::take(self));
            self.covered = span.start.min(previous.span.start)..span.end.max(previous.span.end);
            self.parked = Some(previous);
        }
        self.span = span;
        self.saved = saved;
    }

    #[inline]
    pub(in super::super) fn before_write(&mut self, cells: &[Slot], i: usize) {
        if self.covered.contains(&i) {
            self.before_covered(cells, i);
        }
    }

    // Keep ordinary writes down to a bounds test even when saving
    // a continuation needs to inspect several generations of the log.
    #[inline(never)]
    fn before_covered(&mut self, cells: &[Slot], i: usize) {
        self.prune();
        if self.parked.as_ref().is_some_and(|p| p.span.contains(&i)) {
            self.freeze_parked(cells);
        }
        if self.span.contains(&i) {
            self.remember(cells, i);
        }
    }

    fn prune(&mut self) {
        while self.saved.strong_count() == 0 {
            if self.rewind() {
                continue;
            }
            let Some(previous) = self.parked.take() else {
                *self = Self::default();
                break;
            };
            *self = *previous;
        }
    }

    // If the younger shot died, its changes are still in the registers.
    // Compose both logs, taking the oldest value on duplicate keys.
    fn rewind(&mut self) -> bool {
        let Some(previous) = self.earlier.pop() else {
            return false;
        };
        self.saved = previous.saved;
        if self.undo.is_empty() {
            self.undo = previous.undo;
        } else {
            self.undo.extend(previous.undo);
        }
        true
    }

    fn take_log(&mut self) -> FxHashMap<usize, Slot> {
        self.written.clear();
        std::mem::take(&mut self.undo)
    }

    #[inline]
    fn remember(&mut self, cells: &[Slot], i: usize) {
        let offset = i - self.span.start;
        if let Some(word) = self.written.get_mut(offset / 64) {
            let bit = 1u64 << (offset % 64);
            if *word & bit != 0 {
                debug_assert!(self.undo.contains_key(&i));
                return;
            }
            *word |= bit;
        }
        self.save_first(cells, i);
    }

    fn save_first(&mut self, cells: &[Slot], i: usize) {
        use std::collections::hash_map::Entry;
        match self.undo.entry(i) {
            Entry::Vacant(entry) => {
                entry.insert(cells[i].clone());
            }
            Entry::Occupied(_) => {
                // Allocate only on a repeat, and at most one word per
                // saved register. Large, sparse captures stay sparse.
                let words = self.span.len().div_ceil(64);
                if self.written.is_empty() && words <= self.undo.len() {
                    self.written.resize(words, 0);
                    for &saved in self.undo.keys() {
                        let offset = saved - self.span.start;
                        self.written[offset / 64] |= 1u64 << (offset % 64);
                    }
                }
            }
        }
    }

    pub(in super::super) fn before_range(&mut self, cells: &[Slot], range: Range<usize>) {
        if range.is_empty() || range.end <= self.covered.start || self.covered.end <= range.start {
            return;
        }
        self.prune();
        if self
            .parked
            .as_ref()
            .is_some_and(|p| p.span.start < range.end && range.start < p.span.end)
        {
            self.freeze_parked(cells);
        }
        let start = self.span.start.max(range.start);
        let end = self.span.end.min(range.end);
        if start >= end {
            return;
        }
        if start == self.span.start && end == self.span.end {
            self.freeze(cells);
        } else {
            for i in start..end {
                self.remember(cells, i);
            }
        }
    }

    // Every entry in the current undo log was written after parking,
    // so replay itself can never overwrite a still parked register.
    fn freeze_parked(&mut self, cells: &[Slot]) {
        if let Some(mut previous) = self.parked.take() {
            previous.freeze(cells);
            self.covered = self.span.clone();
        }
    }

    pub(in super::super) fn freeze(&mut self, cells: &[Slot]) {
        self.freeze_parked(cells);
        let mut watch = std::mem::take(self);
        // Reconstruct newest to oldest. Dead layers only contribute their
        // first writes. Adjacent identical versions share one immutable slice.
        let mut image = None;
        loop {
            if let Some(saved) = watch.saved.upgrade() {
                let mut snap = image.take().unwrap_or_else(|| {
                    Snapshot::copy(watch.span.start, &cells[watch.span.clone()])
                });
                if !watch.undo.is_empty() {
                    let data = Rc::make_mut(&mut snap.data);
                    for (i, old) in watch.take_log() {
                        data[i - snap.first] = old;
                    }
                }
                if !watch.earlier.is_empty() {
                    image = Some(snap.clone());
                }
                assert!(saved.set(snap).is_ok());
            }
            if !watch.rewind() {
                break;
            }
        }
    }
}

#[cfg(test)]
mod tests;
