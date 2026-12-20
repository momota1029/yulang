//! §3 and §4b. An immutable binary64 slice. A trim only moves the
//! endpoints. Consumers requiring borrowed Values share one lazy view.
use super::*;
use std::ops::{Deref, Range};

pub(super) struct Floats {
    data: Rc<Vec<f64>>,
    range: Range<usize>,
    values: OnceCell<Box<[Value]>>,
}

impl Deref for Floats {
    type Target = [f64];
    fn deref(&self) -> &Self::Target {
        &self.data[self.range.clone()]
    }
}

impl Floats {
    pub(super) fn part(&self, range: Range<usize>) -> Self {
        let base = self.range.start;
        Self {
            data: self.data.clone(),
            range: base + range.start..base + range.end,
            values: OnceCell::new(),
        }
    }

    pub(super) fn view(&self) -> &[Value] {
        self.values
            .get_or_init(|| self.iter().copied().map(Value::float).collect())
    }
}

impl List {
    pub(super) fn floats(data: Vec<f64>) -> Self {
        if data.is_empty() {
            return Self::default();
        }
        Self(Some(Rc::new(Node::Floats(Floats {
            range: 0..data.len(),
            data: Rc::new(data),
            values: OnceCell::new(),
        }))))
    }

    // A mixed numeric source may have been widened by a later use.
    // Convert once at the boundary, never in a matrix inner loop.
    pub(super) fn as_floats(&self) -> Option<Cow<'_, [f64]>> {
        match self.0.as_deref() {
            None => return Some(Cow::Borrowed(&[])),
            Some(Node::Floats(xs)) => return Some(Cow::Borrowed(xs)),
            _ => (),
        }
        let mut out = Vec::with_capacity(self.len());
        for leaf in self.leaves() {
            match leaf {
                Node::One(x) => out.push(x.real()?),
                Node::Leaf(xs) => {
                    for x in xs.iter() {
                        out.push(x.real()?)
                    }
                }
                Node::Floats(xs) => out.extend_from_slice(xs),
                Node::Lines(_) => return None,
                Node::Link { .. } => unreachable!("only leaves are visited"),
            }
        }
        Some(Cow::Owned(out))
    }

    pub(super) fn packed(&self) -> Option<Self> {
        match self.as_floats()? {
            Cow::Borrowed(_) => Some(self.clone()),
            Cow::Owned(xs) => Some(Self::floats(xs)),
        }
    }
}

impl Node {
    pub(super) fn read(&self, i: usize) -> Option<Value> {
        match self {
            Self::Floats(xs) => xs.get(i).copied().map(Value::float),
            _ => self.item(i).cloned(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn packed(xs: &List) -> &Floats {
        let Some(Node::Floats(chunk)) = xs.0.as_deref() else {
            panic!("expected a packed column")
        };
        chunk
    }

    #[test]
    fn packing_a_view_shares_the_buffer_and_preserves_bits() {
        let x = List::floats(vec![1.0, -0.0, f64::from_bits(0x7ff0_0000_0000_0001), 4.0]);
        let trimmed = x.trim(1, 0).unwrap().trim(0, 1).unwrap();
        let y = trimmed.packed().unwrap();
        assert!(Rc::ptr_eq(&packed(&x).data, &packed(&y).data));
        assert_eq!(y.len(), 2);
        let data = y.as_floats().unwrap();
        assert_eq!(data[0].to_bits(), (-0.0f64).to_bits());
        assert_eq!(data[1].to_bits(), 0x7ff0_0000_0000_0001);
        assert!(packed(&y).values.get().is_none());
        assert_eq!(
            y.slice(),
            [Value::float(-0.0), Value::Float(0x7ff0_0000_0000_0001)]
        );
        assert!(packed(&x).values.get().is_none());
    }

    #[test]
    fn append_walk_display_and_repacking_do_not_expand_float_leaves() {
        let a = List::floats((0..40).map(f64::from).collect());
        let b = List::one(Value::Num(40.into()));
        let joined = a.append(&b).unwrap().append(&a).unwrap();
        let mut walks = Walks::default();
        let copy = joined.packed().unwrap();
        let f = copy.as_floats().unwrap();
        for i in 0..81 {
            let x = if i == 40 {
                Value::Num(40.into())
            } else {
                Value::float((i % 41) as f64)
            };
            assert_eq!(walks.at(0, &joined, i), Some(x.clone()));
            assert_eq!(walks.read(1, &joined, i), Some(x));
            assert_eq!(f[i], (i % 41) as f64);
        }
        assert!(
            copy.display_values()
                .enumerate()
                .all(|(i, x)| *x == Value::float(f[i]))
        );
        let displayed = joined
            .display_values()
            .map(Cow::into_owned)
            .collect::<Vec<_>>();
        assert_eq!(displayed.len(), 81);
        assert_eq!(displayed[40], Value::Num(40.into()));
        let Some(Node::Link { flat, .. }) = joined.0.as_deref() else {
            panic!("expected a join")
        };
        assert!(flat.get().is_none());
        assert_eq!(displayed, joined.slice());
        assert!(packed(&a).values.get().is_none());
        assert!(packed(&copy).values.get().is_none());
    }
}
