//! Yulang.DeferredRegisters. A single first-write log tracks the active
//! loan. An enclosing capture may park one inner loan until their first
//! conflicting write. The parked range is unchanged throughout that time.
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
        let parked = choices.watch.park(cells, &span);
        let saved = Rc::new(OnceCell::new());
        choices.watch = Watch {
            span,
            saved: Rc::downgrade(&saved),
            undo: FxHashMap::default(),
            parked,
        };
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
                    for (i, slot) in std::mem::take(&mut watch.undo) {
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
    saved: Weak<OnceCell<Snapshot>>,
    // Keys are VM register indices. DeferredRegisters.replay admits any
    // enumeration of these distinct first writes.
    undo: FxHashMap<usize, Slot>,
    parked: Option<Box<Watch>>,
}

impl Watch {
    // Limit the nesting to one. A request to an outer handler often
    // returns immediately without ever touching the suspended body.
    fn park(&mut self, cells: &[Slot], outer: &Range<usize>) -> Option<Box<Self>> {
        self.prune();
        if self.parked.is_none()
            && !self.span.is_empty()
            && outer.start <= self.span.start
            && self.span.end <= outer.end
            && self.span != *outer
        {
            return Some(Box::new(std::mem::take(self)));
        }
        self.freeze(cells);
        None
    }

    #[inline]
    pub(in super::super) fn before_write(&mut self, cells: &[Slot], i: usize) {
        if self.span.contains(&i) {
            self.prune();
            if self.span.contains(&i) {
                self.remember(cells, i);
            }
        }
    }

    fn prune(&mut self) {
        if self.saved.strong_count() == 0
            && let Some(inner) = self.parked.take()
        {
            *self = *inner;
        }
        if self.saved.strong_count() == 0 {
            *self = Self::default();
        }
    }

    fn remember(&mut self, cells: &[Slot], i: usize) {
        // Hence replay of this undo table cannot touch a parked range.
        if self.parked.as_ref().is_some_and(|p| p.span.contains(&i)) {
            self.parked.take().unwrap().freeze(cells);
        }
        self.undo.entry(i).or_insert_with(|| cells[i].clone());
    }

    pub(in super::super) fn before_range(&mut self, cells: &[Slot], range: Range<usize>) {
        if range.end <= self.span.start || self.span.end <= range.start {
            return;
        }
        self.prune();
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

    pub(in super::super) fn freeze(&mut self, cells: &[Slot]) {
        if let Some(mut inner) = self.parked.take() {
            inner.freeze(cells);
        }
        let watch = std::mem::take(self);
        if let Some(saved) = watch.saved.upgrade() {
            // capture checked the span. The register file has fixed size
            // throughout the execution of this script.
            saved.get_or_init(|| {
                let mut snap = Snapshot::copy(watch.span.start, &cells[watch.span]);
                let data = Rc::make_mut(&mut snap.data);
                for (i, old) in watch.undo {
                    data[i - snap.first] = old;
                }
                snap
            });
        }
    }
}

#[cfg(test)]
mod tests;
