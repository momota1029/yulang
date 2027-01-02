//! Included under rows::checkpoint::bundled in the private instrumented archive.
use super::*;

pub fn snapshot() -> [[usize; 5]; 2] {
    RECENT.with_borrow(|slots| {
        let mut out = [[0; 5]; 2];
        for ((_, saved), row) in slots.iter().zip(&mut out) {
            assert_eq!(Rc::strong_count(saved), 1);
            row[0] = saved.first.headers.len();
            if let Some(book) = &*saved.history.borrow() {
                assert_eq!(Rc::strong_count(book), 1);
                row[1..].copy_from_slice(&study::inventory(book));
            }
        }
        out
    })
}

pub struct Watch {
    saved: std::rc::Weak<Saved>,
    book: std::rc::Weak<study::Book>,
    schemes: Vec<std::sync::Weak<Scheme>>,
}

pub fn watch() -> Watch {
    RECENT.with_borrow(|slots| {
        let saved = &slots[0].1;
        let h = saved.history.borrow();
        Watch {
            saved: Rc::downgrade(saved),
            book: h.as_ref().map(Rc::downgrade).unwrap_or_default(),
            schemes: h
                .as_ref()
                .map(|b| study::weak_outputs(b))
                .unwrap_or_default(),
        }
    })
}

impl Watch {
    pub fn alive(&self) -> [usize; 4] {
        [
            self.saved.strong_count(),
            self.book.strong_count(),
            self.schemes.len(),
            self.schemes
                .iter()
                .filter(|w| w.strong_count() != 0)
                .count(),
        ]
    }
}

// Drop one history, measuring the release with and without its entry root.
// Retain neither the root nor any weak handles during the ordinary live series.
pub fn release(slot: usize, live: fn() -> u64) -> [u64; 3] {
    RECENT.with_borrow(|slots| {
        let history = slots[slot].1.history.take();
        let root = history.as_ref().and_then(|b| study::entry_root(b));
        let before = live();
        drop(history);
        let during = live();
        drop(root);
        [before, during, live()]
    })
}

pub fn clear() {
    RECENT.with_borrow_mut(|v| v.clear());
}
