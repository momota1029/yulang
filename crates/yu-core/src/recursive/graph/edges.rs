//! A row usually has zero or one edge per direction. Only the other rows
//! own a list in the system's arena. No index into a vertex array or a list arena
//! can reach the high bit: both element types occupy at least one word
//! and allocations are bounded by isize::MAX, also on wasm32.
use smallvec::SmallVec;

type List = SmallVec<[usize; 2]>;
pub(crate) type Lists = Vec<List>;

const MANY: usize = 1 << (usize::BITS - 1);
const EMPTY: usize = usize::MAX;

pub(crate) struct Edges(usize);

impl Edges {
    pub(crate) fn new() -> Self {
        Self(EMPTY)
    }

    // An instruction with one successor only needs the store. Keep
    // promotion and list growth out of the caller's instruction loop.
    #[inline]
    pub(crate) fn push(&mut self, lists: &mut Lists, to: usize) {
        debug_assert!(to < MANY);
        if self.0 == EMPTY {
            self.0 = to;
        } else {
            self.append(lists, to);
        }
    }

    fn append(&mut self, lists: &mut Lists, to: usize) {
        if self.0 < MANY {
            let first = self.0;
            self.0 = MANY | lists.len();
            lists.push(List::from_buf([first, to]));
        } else {
            lists[self.0 - MANY].push(to);
        }
    }

    pub(crate) fn slice<'a>(&'a self, lists: &'a Lists) -> &'a [usize] {
        if self.0 == EMPTY {
            &[]
        } else if self.0 < MANY {
            std::slice::from_ref(&self.0)
        } else {
            &lists[self.0 - MANY]
        }
    }

    // Redirect control transfers to nested handler entrances. The new
    // targets are vertex indices in the same graph, so the high bit stays free.
    #[cfg(feature = "syntax")]
    pub(crate) fn slice_mut<'a>(&'a mut self, lists: &'a mut Lists) -> &'a mut [usize] {
        match self.0 {
            EMPTY => &mut [],
            i if i < MANY => std::slice::from_mut(&mut self.0),
            i => &mut lists[i - MANY],
        }
    }

    // Precision constraints are temporary. A promoted row keeps its slot
    // even when removing the temporary suffix empties the list.
    pub(crate) fn pop(&mut self, lists: &mut Lists) {
        debug_assert!(!self.slice(lists).is_empty());
        if self.0 < MANY {
            self.0 = EMPTY;
        } else {
            lists[self.0 - MANY].pop();
        }
    }

    pub(crate) fn take(&mut self, lists: &mut Lists) -> Vec<usize> {
        let id = std::mem::replace(&mut self.0, EMPTY);
        match id {
            EMPTY => vec![],
            i if i < MANY => vec![i],
            i => std::mem::take(&mut lists[i - MANY]).into_vec(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rows_preserve_order_and_duplicates_after_temporary_edges() {
        let mut lists = Lists::new();
        let (mut a, mut b) = (Edges::new(), Edges::new());
        assert!(a.slice(&lists).is_empty());
        a.push(&mut lists, 0);
        a.pop(&mut lists);
        b.push(&mut lists, 1);
        assert!(lists.is_empty());
        for i in [0, 1, 0, 0, 2] {
            a.push(&mut lists, i);
            b.push(&mut lists, i);
        }
        for n in (0..5).rev() {
            a.pop(&mut lists);
            assert_eq!(a.slice(&lists), &[0, 1, 0, 0, 2][..n]);
        }
        a.push(&mut lists, 3);
        assert_eq!(b.take(&mut lists), vec![1, 0, 1, 0, 0, 2]);
        assert_eq!(a.take(&mut lists), vec![3]);
        assert!(b.slice(&lists).is_empty());
        assert!(a.slice(&lists).is_empty());
    }
}
