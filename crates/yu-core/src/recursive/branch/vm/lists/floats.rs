//! §3 and §4b. Conversion to binary64 for arrays and dense kernels.
use super::*;

impl List {
    // All lanes are independent. Keep the two rounded multiplies
    // before each add/subtract. A NaN propagates to the final write.
    pub(in super::super) fn rotate(&self, other: &Self, c: f64, s: f64) -> Option<[Self; 2]> {
        let n = self.len();
        if n != other.len() {
            return None;
        }
        let mut top = Vec::new();
        let mut bottom = Vec::new();
        top.try_reserve_exact(n).ok()?;
        bottom.try_reserve_exact(n).ok()?;
        let (xs, ys) = (self.as_floats()?, other.as_floats()?);
        let canonical = |x: f64| if x.is_nan() { f64::NAN } else { x };
        for (&x, &y) in xs.iter().zip(ys.iter()) {
            top.push(canonical(c * x + s * y));
            bottom.push(canonical(c * y - s * x));
        }
        Some([Self::floats(top), Self::floats(bottom)])
    }
    pub(in super::super) fn floats(data: Vec<f64>) -> Self {
        Self((!data.is_empty()).then(|| Rc::new(Node::Floats(Packed::new(data)))))
    }

    // A mixed numeric source may have been widened by a later use.
    // Convert once at the boundary, never in a matrix inner loop.
    pub(in super::super) fn as_floats(&self) -> Option<Cow<'_, [f64]>> {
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
                Node::Ints(xs) => out.extend(xs.iter().map(|&x| x as f64)),
                Node::Floats(xs) => out.extend_from_slice(xs),
                Node::Lines(_) | Node::Fields(_) => return None,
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

#[cfg(test)]
mod tests {
    use super::*;

    fn packed(xs: &List) -> &Packed<f64> {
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
        assert!(packed(&x).shares(packed(&y)));
        assert_eq!(y.len(), 2);
        let data = y.as_floats().unwrap();
        assert_eq!(data[0].to_bits(), (-0.0f64).to_bits());
        assert_eq!(data[1].to_bits(), 0x7ff0_0000_0000_0001);
        assert!(!packed(&y).expanded());
        assert_eq!(
            y.slice(),
            [Value::float(-0.0), Value::Float(0x7ff0_0000_0000_0001)]
        );
        assert!(!packed(&x).expanded());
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
        assert!(!packed(&a).expanded());
        assert!(!packed(&copy).expanded());
    }

    #[test]
    fn rotation_matches_the_rounded_scalar_operations() {
        use crate::recursive::branch::{Arithmetic, Op};
        let data = [
            0.0,
            -0.0,
            f64::from_bits(1),
            f64::MIN_POSITIVE,
            1.0 + f64::EPSILON,
            -1.0,
            f64::MAX,
            f64::INFINITY,
            f64::from_bits(0xfff0_0000_0000_0001),
        ];
        let x = List::floats(data.to_vec());
        let y = List::floats(data.into_iter().rev().collect());
        for c in data {
            for s in data {
                let [a, b] = x.rotate(&y, c, s).unwrap();
                let op = |op: Arithmetic, x: f64, y: f64| {
                    let Exit::Return(z) = Op::Real(op)
                        .apply(Value::float(x), Value::float(y))
                        .unwrap()
                    else {
                        unreachable!()
                    };
                    z.real().unwrap()
                };
                let mul = |x, y| op(Arithmetic::Mul, x, y);
                for (i, (&u, &v)) in data.iter().zip(data.iter().rev()).enumerate() {
                    assert_eq!(
                        packed(&a)[i].to_bits(),
                        op(Arithmetic::Add, mul(c, u), mul(s, v)).to_bits()
                    );
                    assert_eq!(
                        packed(&b)[i].to_bits(),
                        op(Arithmetic::Sub, mul(c, v), mul(s, u)).to_bits()
                    );
                }
            }
        }
        assert!(!packed(&x).expanded() && !packed(&y).expanded());
    }
}
