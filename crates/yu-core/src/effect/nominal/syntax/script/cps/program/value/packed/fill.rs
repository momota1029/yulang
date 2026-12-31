//! A checked integer broadcast. Sparse point updates belong to this
//! version. A contiguous consumer can request the dense image once.
use super::*;
use std::cell::OnceCell;

const PATCHES: usize = 32;

pub(super) struct Fill {
    pub(super) len: usize,
    word: i64,
    edits: smallvec::SmallVec<[(usize, i64); PATCHES]>,
    dense: OnceCell<Vec<i64>>,
}

// A copy-on-write split needs only the logical contents. A cached slice
// remains attached to the old immutable version and never changes.
impl Clone for Fill {
    fn clone(&self) -> Self {
        Self {
            len: self.len,
            word: self.word,
            edits: self.edits.clone(),
            dense: OnceCell::new(),
        }
    }
}

impl Fill {
    pub(super) fn get(&self, i: usize) -> Option<i64> {
        if i >= self.len {
            return None;
        }
        if let Some(words) = self.dense.get() {
            return words.get(i).copied();
        }
        Some(
            self.edits
                .iter()
                .rev()
                .find(|e| e.0 == i)
                .map_or(self.word, |e| e.1),
        )
    }

    fn expand(&self, dest: &mut Vec<i64>) -> Option<()> {
        debug_assert!(dest.is_empty());
        dest.try_reserve_exact(self.len).ok()?;
        dest.resize(self.len, self.word);
        for &(i, x) in &self.edits {
            dest[i] = x;
        }
        Some(())
    }

    pub(super) fn words(&self) -> Option<&[i64]> {
        if self.dense.get().is_none() {
            let mut words = Vec::new();
            self.expand(&mut words)?;
            self.dense.set(words).ok()?;
        }
        self.dense.get().map(Vec::as_slice)
    }

    pub(super) fn take_words(&mut self) -> Option<Vec<i64>> {
        if let Some(words) = self.dense.take() {
            return Some(words);
        }
        let mut words = Vec::new();
        self.expand(&mut words)?;
        Some(words)
    }
}

impl V {
    pub(in super::super::super) fn repeated_int(word: i64, len: usize) -> Self {
        let data = Fill {
            len,
            word,
            edits: smallvec::SmallVec::new(),
            dense: OnceCell::new(),
        };
        Self::List(
            0,
            Rc::new(Sequence::Packed(Packed {
                base: Base::Int,
                storage: Storage::Fill(Box::new(data)),
            })),
        )
    }

    // Only whole columns. Slices have different origins and lengths.
    fn fill(&self) -> Option<&Fill> {
        let Self::List(0, seq) = self else {
            return None;
        };
        let Sequence::Packed(Packed {
            storage: Storage::Fill(f),
            ..
        }) = &**seq
        else {
            return None;
        };
        Some(f)
    }

    pub(in super::super::super) fn is_int_fill(&self) -> bool {
        self.fill().is_some()
    }

    // On commit, an already cached vector can move into writable
    // storage. Otherwise, leave room for the complete transaction.
    pub(in super::super::super) fn can_defer_fill(&self, count: usize) -> bool {
        self.fill()
            .is_some_and(|f| f.dense.get().is_some() || count <= PATCHES - f.edits.len())
    }

    pub(in super::super::super) fn can_patch_fill(&self, count: usize) -> bool {
        self.fill()
            .is_some_and(|f| f.dense.get().is_none() && count <= PATCHES - f.edits.len())
    }

    // Consecutive iterations often end and start at the same index.
    // Reclaim superseded entries only when a whole batch would overflow.
    pub(in super::super::super) fn prepare_fill_batch(&mut self, count: usize) -> bool {
        if !self.can_patch_fill(0) {
            return false;
        }
        let f = self.detach_fill();
        if count <= PATCHES - f.edits.len() {
            return true;
        }
        f.edits.dedup_by(|later, earlier| {
            if earlier.0 != later.0 {
                return false;
            }
            earlier.1 = later.1;
            true
        });
        count <= PATCHES - f.edits.len()
    }

    fn detach_fill(&mut self) -> &mut Fill {
        let Self::List(_, seq) = self else {
            unreachable!()
        };
        let Sequence::Packed(Packed {
            storage: Storage::Fill(f),
            ..
        }) = Rc::make_mut(seq)
        else {
            unreachable!()
        };
        f
    }

    // The caller checked every subscript. Keep the log bounded and never
    // modify a version after exposing its dense image to another consumer.
    pub(in super::super::super) fn patch_fill(&mut self, edits: &[(usize, i64)]) -> bool {
        if !self.can_patch_fill(edits.len()) {
            return false;
        }
        let f = self.detach_fill();
        debug_assert!(edits.iter().all(|&(i, _)| i < f.len));
        f.edits.extend_from_slice(edits);
        true
    }

    // Expanding directly into a transaction avoids filling the cache
    // of a version that may be discarded immediately afterwards.
    pub(in super::super::super) fn copy_int_words(&self, dest: &mut Vec<i64>) -> Option<()> {
        if let Some(f) = self.fill() {
            return f.expand(dest);
        }
        let words = self.direct_int_words()?;
        dest.try_reserve_exact(words.len()).ok()?;
        dest.extend_from_slice(words);
        Some(())
    }

    pub(in super::super::super) fn int_word(&self, i: usize) -> Option<i64> {
        if let Some(words) = self.direct_int_words() {
            return words.get(i).copied();
        }
        self.fill()?.get(i)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preparing_a_batch_keeps_the_last_edit_of_each_run_and_old_owners() {
        let mut xs = V::repeated_int(4, 2048);
        for i in 0..PATCHES {
            assert!(xs.patch_fill(&[(i / 2, i as i64)]));
        }
        let saved = xs.clone();
        assert!(xs.prepare_fill_batch(2));
        assert!(!saved.can_patch_fill(1));
        for i in 0..PATCHES / 2 {
            assert_eq!(xs.int_word(i), Some((2 * i + 1) as i64));
        }
        assert!(xs.patch_fill(&[(0, -1), (0, -2)]));
        assert_eq!(xs.int_word(0), Some(-2));
        assert_eq!(saved.int_word(0), Some(1));
    }

    #[test]
    fn fill_splits_without_invalidating_an_older_dense_view() -> Run<()> {
        let mut xs = V::repeated_int(-9, 2048);
        let V::List(0, seq) = &xs else { unreachable!() };
        let weak = Rc::downgrade(seq);
        assert!(xs.patch_fill(&[(0, 3), (1, 5), (0, 7)]));
        assert!(weak.upgrade().is_none());
        let mut other = xs.clone();
        assert!(other.patch_fill(&[(0, 11)]));
        assert_eq!(other.int_word(0), Some(11));
        assert_eq!(xs.int_word(0), Some(7));
        assert_eq!(xs.int_word(2048), None);
        assert!(xs.fill().unwrap().dense.get().is_none());

        let saved = xs.clone();
        let words = saved.fill().unwrap().words().unwrap();
        assert_eq!(&words[..3], &[7, 5, -9]);
        assert!(!xs.patch_fill(&[(1, 17)]));
        xs.writable_words(Base::Int).unwrap()[1] = 17;
        assert_eq!(xs.int_word(1), Some(17));
        assert_eq!(words[1], 5);
        let mut tail = saved.project(&Projection::Rest(1, 0))?;
        assert!(!tail.patch_fill(&[(0, 25)]));
        let moved = tail.writable_words(Base::Int).unwrap();
        assert_eq!(moved.len(), 2047);
        moved[0] = 25;
        assert!(matches!(tail.at(0)?, V::Small(25)));
        assert_eq!(saved.int_word(1), Some(5));
        Ok(())
    }

    #[test]
    fn a_dense_consumer_sees_the_latest_edit_and_the_next_write_reuses_the_image() {
        let mut xs = V::repeated_int(4, 2048);
        for i in 0..PATCHES {
            assert!(xs.patch_fill(&[(42, i as i64)]));
        }
        assert!(!xs.patch_fill(&[(42, -4)]));
        let words = xs.fill().unwrap().words().unwrap();
        assert_eq!(words[42], (PATCHES - 1) as i64);
        let ptr = words.as_ptr();
        assert!(xs.can_defer_fill(16));
        let writable = xs.writable_words(Base::Int).unwrap();
        assert_eq!(writable.as_ptr(), ptr);
        writable[42] = -4;
        assert_eq!(xs.int_word(42), Some(-4));
    }
}
