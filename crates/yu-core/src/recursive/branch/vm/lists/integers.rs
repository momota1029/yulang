//! ColumnSum.pack_eq. Only pack a whole leaf when every conversion
//! succeeds. A late wide integer keeps the original values available.
use super::{BigInt, List, Node, Packed, Rc, Value};

pub(super) fn word(value: &Value) -> Option<i64> {
    let Value::Num(n) = value else { return None };
    i64::try_from(n).ok()
}

impl List {
    pub(in super::super) fn ints(data: Vec<i64>) -> Self {
        Self((!data.is_empty()).then(|| Rc::new(Node::Ints(Packed::new(data)))))
    }

    pub(super) fn range(start: &BigInt, end: &BigInt) -> Self {
        if let (Ok(a), Ok(b)) = (i64::try_from(start), i64::try_from(end)) {
            return Self::ints((a..=b).collect());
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
                Node::Lines(_) | Node::Floats(_) => return None,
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
