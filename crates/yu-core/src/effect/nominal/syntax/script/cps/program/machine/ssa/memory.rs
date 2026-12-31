//! A cell owns one private vector during a traversal. Snapshots in the VM
//! stay live until publication. Only the visible, checked prefix is a list.
use super::*;

pub(super) struct Array {
    pub offset: usize,
    pub writes: usize,
    pub pushes: usize,
}

pub(super) struct Buffer {
    pub words: Vec<i64>,
    pub limit: usize,
    initial: usize,
}

impl Array {
    pub fn bind(&self, input: &V, steps: usize, budget: &mut usize) -> Option<Buffer> {
        if input.mobile() {
            return None;
        }
        let column = Column::new(input)?;
        if column.kind() != Kind::Int {
            return None;
        }
        let len = input.len().ok()?;
        // Reserve space for at most the statically unrolled pushes. A
        // dynamically longer path must fail its capacity guard and retry.
        let limit = len.checked_add(self.pushes.checked_mul(steps)?)?;
        *budget = budget.checked_sub(limit)?;
        let mut words = Vec::new();
        words.try_reserve_exact(len).ok()?;
        match column.view()? {
            columns::View::Words(xs) => words.extend_from_slice(xs),
            view => {
                for i in 0..len {
                    words.push(view.get(i as i64)?);
                }
            }
        }
        if words.len() != len {
            return None;
        }
        Some(Buffer {
            words,
            limit,
            initial: len,
        })
    }
}

impl Buffer {
    // Avoid paying for a large upper bound in a short interpreted loop.
    #[inline]
    pub fn push(&mut self, x: i64) -> Option<()> {
        if self.words.len() >= self.limit {
            return None;
        }
        self.words.try_reserve(1).ok()?;
        self.words.push(x);
        Some(())
    }

    pub fn finish(mut self, array: &Array) -> Option<V> {
        let len = self.words.len();
        if len == 0 || (array.writes == array.pushes && len == self.initial) {
            return None;
        }
        // An early break or a sparse append should not pin the full
        // scratch buffer for the lifetime of a short result.
        if self.words.capacity() > 4 * len.max(64) {
            self.words.shrink_to_fit();
        }
        Some(V::packed(Base::Int, self.words, None))
    }
}
