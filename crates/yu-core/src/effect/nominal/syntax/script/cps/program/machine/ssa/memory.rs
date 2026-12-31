//! A cell owns its updates until publication. A large, fixed-size vector
//! can keep a small private write log until it needs a full copy.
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
    pending: Option<Pending>,
}

const MIN_WORDS: usize = 1024;
const WRITES: usize = 16;
const READS: usize = 64;

struct Pending {
    base: V,
    edits: Vec<(usize, i64)>,
    reads: usize,
}

fn apply(words: &mut [i64], edits: Vec<(usize, i64)>) {
    for (i, x) in edits {
        words[i] = x;
    }
}

impl Array {
    pub fn bind(
        &self,
        input: &V,
        steps: usize,
        budget: &mut usize,
        can_break: bool,
    ) -> Option<Buffer> {
        if input.mobile() {
            return None;
        }
        let len = input.len().ok()?;
        let limit = len.checked_add(self.pushes.checked_mul(steps)?)?;
        // Charge the full size even when no copy will be needed.
        *budget = budget.checked_sub(limit)?;
        let mut buffer = Buffer {
            words: Vec::new(),
            limit,
            initial: len,
            pending: None,
        };
        // Require a whole, unshared vector. A shared slice could force a
        // copy of a much larger backing store at publication.
        if can_break
            && self.pushes == 0
            && len >= MIN_WORDS
            && let V::List(0, owner) = input
            && std::rc::Rc::strong_count(owner) == 1
            && input.direct_int_words().is_some()
        {
            buffer.pending = Some(Pending {
                base: input.clone(),
                edits: Vec::new(),
                reads: 0,
            });
            return Some(buffer);
        }
        let column = Column::new(input)?;
        if column.kind() != Kind::Int {
            return None;
        }
        buffer.words.try_reserve_exact(len).ok()?;
        match column.view()? {
            columns::View::Words(xs) => buffer.words.extend_from_slice(xs),
            view => {
                for i in 0..len {
                    buffer.words.push(view.get(i as i64)?);
                }
            }
        }
        (buffer.words.len() == len).then_some(buffer)
    }
}

impl Buffer {
    #[inline]
    pub fn len(&self) -> usize {
        if self.pending.is_some() {
            self.initial
        } else {
            self.words.len()
        }
    }

    // Flush on a long traversal, or before taking a native pointer.
    pub fn materialize(&mut self) -> Option<()> {
        if let Some(p) = self.pending.take() {
            self.words.try_reserve_exact(self.initial).ok()?;
            self.words.extend_from_slice(p.base.direct_int_words()?);
            apply(&mut self.words, p.edits);
        }
        Some(())
    }

    #[inline]
    pub fn read(&mut self, i: usize) -> Option<i64> {
        if let Some(p) = &mut self.pending {
            // Bound the cost of searching a few writes in a read-heavy loop.
            if p.reads < READS {
                p.reads += 1;
                for &(j, x) in p.edits.iter().rev() {
                    if i == j {
                        return Some(x);
                    }
                }
                return p.base.direct_int_words()?.get(i).copied();
            }
            self.materialize()?;
        }
        self.words.get(i).copied()
    }

    #[inline]
    pub fn write(&mut self, i: usize, x: i64) -> Option<()> {
        if let Some(p) = &mut self.pending {
            if i >= self.initial {
                return None;
            }
            if p.edits.len() < WRITES {
                if p.edits.is_empty() {
                    p.edits.try_reserve_exact(WRITES).ok()?;
                }
                p.edits.push((i, x));
                return Some(());
            }
            self.materialize()?;
        }
        *self.words.get_mut(i)? = x;
        Some(())
    }

    #[inline]
    pub fn push(&mut self, x: i64) -> Option<()> {
        if self.pending.is_some() || self.words.len() >= self.limit {
            return None;
        }
        self.words.try_reserve(1).ok()?;
        self.words.push(x);
        Some(())
    }

    pub fn publish(mut self, array: &Array, dest: &mut V) {
        if let Some(Pending { base, edits, .. }) = self.pending {
            if !edits.is_empty() {
                // The activation still owns the same slot and no instruction
                // wrote to it. Drop our snapshot before invalidating weak
                // readers and applying the checked edits in program order.
                drop(base);
                let words = dest
                    .writable_words(Base::Int)
                    .expect("bound integer vector");
                apply(words, edits);
            }
            return;
        }
        let len = self.words.len();
        if len == 0 || (array.writes == array.pushes && len == self.initial) {
            return;
        }
        if self.words.capacity() > 4 * len.max(64) {
            self.words.shrink_to_fit();
        }
        *dest = V::packed(Base::Int, self.words, None);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixed() -> Array {
        Array {
            offset: 0,
            writes: 1,
            pushes: 0,
        }
    }

    fn data() -> V {
        V::packed(Base::Int, vec![3; MIN_WORDS], None)
    }

    #[test]
    fn a_short_log_reads_the_last_value_and_publishes_in_order() {
        let mut src = data();
        let arr = fixed();
        let mut budget = MIN_WORDS;
        let mut m = arr.bind(&src, 64, &mut budget, true).unwrap();
        assert_eq!(m.len(), MIN_WORDS);
        for i in 0..WRITES {
            m.write(4, i as i64).unwrap();
            assert_eq!(m.read(4), Some(i as i64));
        }
        assert!(m.pending.is_some() && m.words.is_empty());
        assert_eq!(src.direct_int_words().unwrap()[4], 3);
        m.publish(&arr, &mut src);
        assert_eq!(src.direct_int_words().unwrap()[4], (WRITES - 1) as i64);
    }

    #[test]
    fn both_limits_materialize_only_the_private_version() {
        for long_read in [false, true] {
            let src = data();
            let mut budget = MIN_WORDS;
            let mut m = fixed().bind(&src, 64, &mut budget, true).unwrap();
            assert_eq!(budget, 0);
            m.write(1, 47).unwrap();
            if long_read {
                for _ in 0..READS {
                    assert_eq!(m.read(1), Some(47));
                }
                assert!(m.pending.is_some());
                assert_eq!(m.read(0), Some(3));
            } else {
                for i in 1..WRITES {
                    m.write(0, i as i64).unwrap();
                }
                assert!(m.pending.is_some());
                m.write(0, 42).unwrap();
                assert_eq!(m.read(0), Some(42));
            }
            assert!(m.pending.is_none());
            assert_eq!(m.read(1), Some(47));
            drop(m);
            assert_eq!(src.direct_int_words().unwrap()[1], 3);
        }
    }

    #[test]
    fn rejected_indices_and_aliases_leave_the_owner_intact() {
        let src = data();
        let mut budget = 2 * MIN_WORDS;
        let mut m = fixed().bind(&src, 64, &mut budget, true).unwrap();
        assert!(m.write(MIN_WORDS, 42).is_none());
        assert!(m.read(MIN_WORDS).is_none());
        assert!(m.push(3).is_none());
        assert!(m.pending.is_some());
        let mut other = fixed().bind(&src, 64, &mut budget, true).unwrap();
        assert!(other.pending.is_none());
        other.write(0, 13).unwrap();
        assert_eq!(m.read(0), Some(3));
        assert!(fixed().bind(&src, 64, &mut budget, true).is_none());
    }
}
