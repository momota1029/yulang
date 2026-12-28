//! A handler starts a new array. This permits a single cut per
//! descriptor, including when a guard forwards to an outer handler.
//! A window has no mutable access to its array, even with one owner.

use super::chain::Chain;
use std::rc::Rc;

pub(crate) struct Stack<T> {
    fresh: Vec<T>,
    old: Vec<Window<T>>,
}

pub(crate) struct Window<T> {
    frames: Rc<Vec<T>>,
    lo: usize,
    hi: usize,
}

pub(crate) type Saved<T> = Chain<Window<T>>;

impl<T> Default for Stack<T> {
    fn default() -> Self {
        Self {
            fresh: Vec::new(),
            old: Vec::new(),
        }
    }
}

impl<T> Stack<T> {
    #[cfg(feature = "syntax")]
    pub fn is_empty(&self) -> bool {
        self.fresh.is_empty() && self.old.is_empty()
    }

    // Old windows are nonempty. seal and inside exclude empty
    // windows, pop removes the descriptor when it reaches lo.
    #[cfg(feature = "syntax")]
    #[inline]
    pub fn top(&self) -> Option<&T> {
        self.fresh.last().or_else(|| {
            let w = self.old.last()?;
            debug_assert!(w.lo < w.hi);
            Some(&w.frames[w.hi - 1])
        })
    }

    #[cfg(feature = "syntax")]
    pub fn frames(&self) -> impl Iterator<Item = &T> {
        self.fresh.iter().rev().chain(
            self.old
                .iter()
                .rev()
                .flat_map(|w| w.frames[w.lo..w.hi].iter().rev()),
        )
    }

    // The dispatch certificate reads inputs before any cut. A delimiter
    // is the first element of its window, even after restoring a slice.
    #[cfg(all(test, feature = "syntax"))]
    pub(crate) fn delimiters(&self) -> impl Iterator<Item = &T> {
        self.fresh
            .first()
            .into_iter()
            .chain(self.old.iter().rev().map(Window::first))
    }

    // The Script recorder reads the physical layout before any cut.
    #[cfg(all(test, feature = "syntax"))]
    pub(crate) fn layout(&self) -> (&[T], &[Window<T>]) {
        (&self.fresh, &self.old)
    }

    pub fn push(&mut self, frame: T) {
        self.fresh.push(frame);
    }

    pub fn delimiter(&mut self, frame: T) {
        self.freeze();
        self.push(frame);
    }

    fn freeze(&mut self) {
        if let Some(w) = self.seal() {
            self.old.push(w);
        }
    }

    fn seal(&mut self) -> Option<Window<T>> {
        if self.fresh.is_empty() {
            return None;
        }
        let hi = self.fresh.len();
        Some(Window {
            frames: Rc::new(std::mem::take(&mut self.fresh)),
            lo: 0,
            hi,
        })
    }

    /// Windows of a saved continuation arrive outermost first. New
    /// frames get a fresh private buffer, even on the second resume.
    pub fn restore(&mut self, saved: &Saved<T>) {
        self.freeze();
        self.old.extend(saved.iter().map(|w| Window {
            frames: w.frames.clone(),
            lo: w.lo,
            hi: w.hi,
        }));
    }

    pub fn cut(&mut self) -> Option<Window<T>> {
        // A first request can hand its array straight to the capture
        // without allocating a temporary descriptor stack.
        self.seal().or_else(|| self.old.pop())
    }

    pub fn pop(&mut self) -> Option<T>
    where
        T: Clone,
    {
        if let Some(f) = self.fresh.pop() {
            return Some(f);
        }
        let w = self.old.last_mut()?;
        w.hi -= 1;
        let f = w.frames[w.hi].clone();
        if w.hi == w.lo {
            self.old.pop();
        }
        Some(f)
    }
}

impl<T> Window<T> {
    #[cfg(all(test, feature = "syntax"))]
    pub(crate) fn layout(&self) -> (&[T], usize, usize) {
        (&self.frames, self.lo, self.hi)
    }

    pub fn first(&self) -> &T {
        &self.frames[self.lo]
    }

    pub fn len(&self) -> usize {
        self.hi - self.lo
    }

    /// The continuation given to the arm excludes the matching handler.
    /// The entire window remains available to forward the original request.
    pub fn inside(&self, saved: &Saved<T>) -> Saved<T> {
        if self.len() == 1 {
            saved.clone()
        } else {
            saved.cons(Self {
                frames: self.frames.clone(),
                lo: self.lo + 1,
                hi: self.hi,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(feature = "syntax")]
    #[test]
    fn top_matches_the_logical_stack_across_cuts_and_repeated_restores() {
        let mut s = Stack::default();
        assert_eq!(s.top(), None);
        for i in 0..3 {
            s.push(i);
            assert_eq!(s.top(), Some(&i));
        }
        let saved = s.cut().unwrap().inside(&Saved::default());
        assert_eq!(s.top(), None);
        s.push(7);
        s.restore(&saved);
        s.delimiter(4);
        s.push(5);
        s.restore(&saved);
        s.push(6);
        for expected in [6, 2, 1, 5, 4, 2, 1, 7] {
            assert_eq!(s.top(), s.frames().next());
            assert_eq!(s.top(), Some(&expected));
            assert_eq!(s.pop(), Some(expected));
        }
        assert_eq!(s.top(), None);
    }

    #[test]
    fn resuming_twice_shares_the_allocation_and_separates_fresh_writes() {
        // No Clone implementation. Capturing and restoring cannot
        // copy a single frame out of the original allocation.
        struct Unique(usize);
        let mut a = Stack::default();
        for i in 0..8192 {
            a.push(Unique(i));
        }
        let data = a.fresh.as_ptr();
        let captured = a.cut().unwrap();
        assert_eq!(captured.frames.as_ptr(), data);
        assert_eq!(a.old.capacity(), 0);
        let k = Saved::default().cons(captured);
        let mut b = Stack::default();
        a.restore(&k);
        b.restore(&k);
        a.push(Unique(4));
        b.push(Unique(5));
        assert!(Rc::ptr_eq(&a.old[0].frames, &b.old[0].frames));
        assert_eq!(b.old[0].frames.as_ptr(), data);
        assert_eq!(a.fresh[0].0, 4);
        assert_eq!(b.fresh[0].0, 5);
        assert_eq!(k.iter().next().unwrap().len(), 8192);
    }
}
