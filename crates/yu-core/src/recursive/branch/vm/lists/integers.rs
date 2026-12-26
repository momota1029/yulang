//! ColumnSum.pack_eq. Only pack a whole leaf when every conversion
//! succeeds. A late wide integer keeps the original values available.
use super::super::choices::Choices;
use super::{BigInt, Instruction, List, Node, Op, Packed, Rc, Slot, Value};

impl Instruction {
    #[inline]
    pub(in super::super) fn write_range(&self, cells: &mut [Slot], choices: &mut Choices) -> bool {
        let Op::Range(a, b) = self.op else {
            return false;
        };
        if self.cast.is_some() {
            return false;
        }
        let read = |i: usize| word(&cells.get(i)?.atom()?.value);
        let (Some(a), Some(b)) = (read(a), read(b)) else {
            return false;
        };
        // OrderedLoops.recycle_eq. Save every watch and choice before
        // checking ownership. A saved old value itself precludes reuse.
        let Some(dst) = choices.destination(cells, self.to) else {
            return false;
        };
        if let Slot::List(List(Some(root))) = dst
            && let Some(Node::Ints(super::Words::Stored(xs))) = Rc::get_mut(root)
            && xs.refill(a, b)
        {
            return true;
        }
        *dst = Slot::List(List::word_range(a, b));
        true
    }
}

pub(super) fn word(value: &Value) -> Option<i64> {
    let Value::Num(n) = value else { return None };
    i64::try_from(n).ok()
}

impl List {
    pub(in super::super) fn ints(data: Vec<i64>) -> Self {
        Self(
            (!data.is_empty())
                .then(|| Rc::new(Node::Ints(super::Words::Stored(Packed::new(data))))),
        )
    }

    fn word_range(a: i64, b: i64) -> Self {
        Self::ints((a..=b).collect())
    }

    pub(super) fn range(start: &BigInt, end: &BigInt) -> Self {
        if let (Ok(a), Ok(b)) = (i64::try_from(start), i64::try_from(end)) {
            return Self::word_range(a, b);
        }
        let mut x = start.clone();
        let mut out = Vec::new();
        while &x <= end {
            out.push(Value::Num(x.clone()));
            x += 1;
        }
        Self::leaf(out)
    }

    // Used only at a flattening boundary, never for ordinary append.
    // Do not build a second, tagged copy of a successfully packed join.
    pub(super) fn flat_column(&self) -> Self {
        let Some(Node::Link { .. }) = self.0.as_deref() else {
            return self.clone();
        };
        self.collect_words().unwrap_or_else(|| {
            self.slice();
            self.clone()
        })
    }

    pub(super) fn collect_words(&self) -> Option<Self> {
        let mut out = Vec::new();
        for leaf in self.leaves() {
            match leaf {
                Node::Ints(xs) => out.extend_from_slice(xs),
                Node::Lines(_) | Node::Fields(_) | Node::Floats(_) => return None,
                _ => {
                    for item in leaf.chunk() {
                        out.push(word(item)?);
                    }
                }
            }
        }
        Some(Self::ints(out))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::recursive::branch::vm::lists::Walks;

    fn words(xs: &List) -> &Packed<i64> {
        let Some(Node::Ints(data)) = xs.0.as_deref() else {
            panic!("expected packed integers")
        };
        data
    }

    fn list(slot: &Slot) -> &List {
        let Slot::List(xs) = slot else {
            panic!("expected list")
        };
        xs
    }

    fn replace_range(cells: &mut [Slot], choices: &mut Choices) {
        let op = Instruction {
            to: 2,
            cast: None,
            op: Op::Range(0, 1),
        };
        assert!(op.write_range(cells, choices));
        let new = list(&cells[2]);
        assert_eq!(&**words(new), &[7, 8, 9]);
        assert!(!words(new).expanded());
        assert_eq!(new.slice()[0], Value::Num(7.into()));
    }

    fn initial() -> [Slot; 4] {
        [
            Slot::scalar(Value::Num(7.into())),
            Slot::scalar(Value::Num(9.into())),
            Slot::List(List::word_range(1, 3)),
            Slot::scalar(Value::Bit(true)),
        ]
    }

    #[test]
    fn last_owner_reuses_the_buffer_and_invalidates_the_old_view() {
        let mut cells = initial();
        let old = list(&cells[2]);
        assert_eq!(old.slice()[0], Value::Num(1.into()));
        let addr = words(old).as_ptr();
        replace_range(&mut cells, &mut Choices::default());
        assert_eq!(addr, words(list(&cells[2])).as_ptr());
    }

    #[test]
    fn aliases_subranges_and_weak_cursors_prevent_reuse() {
        for trim in [false, true] {
            let mut cells = initial();
            let old = list(&cells[2]);
            let alias = if trim {
                old.trim(0, 1).unwrap()
            } else {
                old.clone()
            };
            replace_range(&mut cells, &mut Choices::default());
            assert_eq!(words(&alias)[0], 1);
            assert!(!words(&alias).shares(words(list(&cells[2]))));
        }
        let mut cells = initial();
        let weak = Rc::downgrade(list(&cells[2]).0.as_ref().unwrap());
        replace_range(&mut cells, &mut Choices::default());
        assert!(weak.upgrade().is_none());
    }

    #[test]
    fn choice_snapshot_is_saved_before_testing_uniqueness() {
        let mut cells = initial();
        let mut choices = Choices::default();
        choices.offer(2..6, 2, 3, true, 7, Default::default());
        replace_range(&mut cells, &mut choices);
        assert_eq!(choices.resolve(6, false, &mut cells).unwrap().0, 7);
        assert_eq!(&**words(list(&cells[2])), &[1, 2, 3]);
    }

    #[test]
    fn shared_views_joins_and_writes_do_not_force_tagged_copies() {
        let xs = List::range(&(-5).into(), &1000.into());
        let part = xs.trim(3, 1).unwrap().trim(2, 0).unwrap();
        assert!(words(&part).shares(words(&xs)));
        let joined = part.append(&List::one(Value::Num(1000.into()))).unwrap();
        let flat = joined.flat_column();
        assert!(flat.equal_ints(&joined));
        let edited = part.replace(70, &Value::Num(77.into())).unwrap();
        let mut walks = Walks::default();
        for i in 0..1000 {
            let n = Value::Num(i.into());
            assert_eq!(walks.read(0, &part, i), Some(n.clone()));
            assert_eq!(
                walks.at(1, &edited, i),
                Some(if i == 70 { Value::Num(77.into()) } else { n })
            );
        }
        assert!(!edited.equal_ints(&part));
        assert!(
            edited
                .leaves()
                .all(|leaf| matches!(leaf, Node::Ints(xs) if !xs.expanded()))
        );
        assert_eq!(joined.display_values().count(), 1001);
        for list in [&xs, &part, &flat] {
            assert!(!words(list).expanded());
        }
    }

    #[test]
    fn wide_integer_updates_and_ranges_are_lossless() {
        let start = BigInt::from(i64::MAX);
        let end = &start + 1;
        let pair = List::range(&start, &end);
        let wide = Value::Num(end);
        assert_eq!(pair.slice(), [Value::Num(start.clone()), wide.clone()]);
        let xs = List::range(&0.into(), &63.into());
        let changed = xs.replace(16, &wide).unwrap();
        let joined = changed.append(&List::one(Value::Num(start))).unwrap();
        assert!(joined.collect_words().is_none());
        assert_eq!(joined.flat_column().slice()[16], wide);
        assert_eq!(words(&xs)[16], 16);
        assert!(!words(&xs).expanded());
        assert!(matches!(changed.leaves().last(), Some(Node::Ints(_))));
    }

    #[test]
    fn integer_to_binary64_agrees_with_the_scalar_conversion_at_rounding_boundaries() {
        let data = vec![
            i64::MIN,
            i64::MIN + 1,
            -(1 << 53) - 1,
            (1 << 53) + 1,
            (1 << 53) + 3,
            i64::MAX,
        ];
        let column = List::ints(data.clone());
        for (&got, x) in column.as_floats().unwrap().iter().zip(data) {
            assert_eq!(
                got.to_bits(),
                Value::Num(x.into()).real().unwrap().to_bits()
            );
        }
        assert!(!words(&column).expanded());
    }
}
