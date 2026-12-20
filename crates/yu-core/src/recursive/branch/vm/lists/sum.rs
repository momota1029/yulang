//! ColumnSum.sum_eq and chunks_eq. Carry the accumulator across leaf
//! boundaries. Never restart a traversal after integer overflow.
use super::{BigInt, List, Node, Value};

impl List {
    pub(in super::super) fn sum_prefix(&self, end: usize, seed: &Value) -> Option<Value> {
        if end == 0 || end != self.len().checked_sub(1)? {
            return None;
        }
        match seed {
            Value::Num(n) => {
                let mut sum = Total::new(n);
                self.prefix(end, |leaf, count| {
                    match leaf {
                        Node::Ints(xs) => sum.words(&xs[..count]),
                        Node::One(_) | Node::Leaf(_) => {
                            for item in &leaf.chunk()[..count] {
                                let Value::Num(n) = item else { return None };
                                *sum.widened() += n;
                            }
                        }
                        _ => return None,
                    }
                    Some(())
                })?;
                Some(Value::Num(sum.finish()))
            }
            Value::Float(bits) => {
                let mut sum = f64::from_bits(*bits);
                self.prefix(end, |leaf, count| {
                    match leaf {
                        Node::Floats(xs) => {
                            for &x in &xs[..count] {
                                sum += x;
                            }
                        }
                        Node::One(_) | Node::Leaf(_) => {
                            for item in &leaf.chunk()[..count] {
                                let Value::Float(x) = item else { return None };
                                sum += f64::from_bits(*x);
                            }
                        }
                        _ => return None,
                    }
                    Some(())
                })?;
                // NaN propagates through the remaining additions.
                Some(Value::float(if sum.is_nan() { f64::NAN } else { sum }))
            }
            _ => None,
        }
    }

    fn prefix(
        &self,
        mut end: usize,
        mut visit: impl FnMut(&Node, usize) -> Option<()>,
    ) -> Option<()> {
        for leaf in self.leaves() {
            let len = match leaf {
                Node::Ints(xs) => xs.len(),
                Node::Floats(xs) => xs.len(),
                Node::One(_) | Node::Leaf(_) => leaf.chunk().len(),
                _ => return None,
            };
            let take = len.min(end);
            visit(leaf, take)?;
            end -= take;
            if end == 0 {
                return Some(());
            }
        }
        None
    }
}

// A reduction can only borrow a whole numeric leaf. In particular,
// deciding whether to take this path never materializes an append tree.
#[derive(Clone, Copy)]
pub(in super::super) enum Column<'a> {
    Int(&'a [i64]),
    Float(&'a [f64]),
}

impl List {
    pub(in super::super) fn column(&self, last: usize) -> Option<Column<'_>> {
        match self.0.as_deref()? {
            Node::Ints(xs) if last < xs.len() => Some(Column::Int(xs)),
            Node::Floats(xs) if last < xs.len() => Some(Column::Float(xs)),
            _ => None,
        }
    }
}

pub(in super::super) enum Total {
    Word(i64),
    Wide(BigInt),
}

impl Total {
    pub(in super::super) fn new(n: &BigInt) -> Self {
        match i64::try_from(n) {
            Ok(x) => Self::Word(x),
            Err(_) => Self::Wide(n.clone()),
        }
    }

    pub(in super::super) fn widened(&mut self) -> &mut BigInt {
        if let Self::Word(x) = *self {
            *self = Self::Wide(x.into());
        }
        let Self::Wide(x) = self else { unreachable!() };
        x
    }

    pub(in super::super) fn add(&mut self, x: i64) {
        if let Self::Word(n) = self
            && let Some(next) = n.checked_add(x)
        {
            *n = next;
        } else {
            *self.widened() += x;
        }
    }

    fn words(&mut self, xs: &[i64]) {
        let mut it = xs.iter();
        if let Self::Word(s) = self {
            for &x in it.by_ref() {
                let Some(next) = s.checked_add(x) else {
                    *self.widened() += x;
                    break;
                };
                *s = next;
            }
        }
        if let Self::Wide(sum) = self {
            for &x in it {
                *sum += x;
            }
        }
    }

    pub(in super::super) fn finish(self) -> BigInt {
        match self {
            Self::Word(n) => n.into(),
            Self::Wide(n) => n,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn last_item_stays_in_the_vm_and_a_mismatched_bound_declines() {
        let xs = List::ints(vec![i64::MAX, 1, 2, 3, 55]);
        let zero = Value::Num(0.into());
        for n in [0, 1, 3, 5, usize::MAX] {
            assert_eq!(xs.sum_prefix(n, &zero), None);
        }
        let expected = BigInt::from(i64::MAX) + 6;
        assert_eq!(xs.sum_prefix(4, &zero), Some(Value::Num(expected)));
        assert!(matches!(xs.0.as_deref(), Some(Node::Ints(data)) if !data.expanded()));
    }

    #[test]
    fn an_overflow_can_span_leaves_and_return_to_the_word_range() {
        let xs = List::ints(vec![i64::MIN, -1])
            .append(&List::ints(vec![i64::MAX, 0]))
            .unwrap();
        assert_eq!(
            xs.sum_prefix(3, &Value::Num(0.into())),
            Some(Value::Num((-2).into()))
        );
    }

    #[test]
    fn ordered_binary64_sum_preserves_negative_zero_and_canonical_nan() {
        let neg = Value::float(-0.0);
        let zeros = List::floats(vec![-0.0, -0.0, 1.0]);
        assert_eq!(zeros.sum_prefix(2, &neg), Some(neg.clone()));
        let xs = List::floats(vec![f64::INFINITY, f64::NEG_INFINITY, 1.0, 3.0]);
        assert_eq!(xs.sum_prefix(3, &neg), Some(Value::float(f64::NAN)));
        assert!(matches!(xs.0.as_deref(), Some(Node::Floats(data)) if !data.expanded()));
    }
}
