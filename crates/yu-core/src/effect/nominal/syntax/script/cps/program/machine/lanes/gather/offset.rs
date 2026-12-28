//! Only a translation of the current row or a subtraction from a
//! fixed integer. Resolve captures for this invocation alone.
use super::super::Arithmetic;
use super::super::real::{Op, SLOTS};
use super::{V, inputs, traversal};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Offset {
    Forward(i64),
    Backward(i64),
}

impl Offset {
    pub(super) fn resolve(
        bound: &traversal::Bound<'_>,
        item: u8,
        index: Option<u8>,
    ) -> Option<Self> {
        let index = index.unwrap_or(item);
        if index == item {
            return Some(Self::Forward(0));
        }
        Self::derived(bound, item, index)
    }

    fn derived(bound: &traversal::Bound<'_>, item: u8, index: u8) -> Option<Self> {
        // The builder assigns a fresh position to every calculation.
        // Joins write fresh slots with Copy. Never infer a constant
        // from just one arm, a seed, or a value from another column.
        let mut constants = [None; SLOTS];
        for (input, &v) in bound.plan.inputs.iter().zip(&bound.values) {
            if let (inputs::Kind::Value(k), V::Small(x)) = (input.kind, v) {
                constants[k as usize] = Some(*x);
            }
        }
        for &op in &bound.plan.code.ops {
            match op {
                Op::Integer(d, n) => constants[d as usize] = Some(n),
                Op::Binary(d, op, x, y) if d == index => {
                    let left = constants[x as usize];
                    let right = constants[y as usize];
                    return match op {
                        Arithmetic::Add if x == item => Some(Self::Forward(right?)),
                        Arithmetic::Add if y == item => Some(Self::Forward(left?)),
                        Arithmetic::Sub if x == item => Some(Self::Forward(right?.checked_neg()?)),
                        Arithmetic::Sub if y == item => Some(Self::Backward(left?)),
                        _ => None,
                    };
                }
                Op::Binary(d, op, x, y) => {
                    let a = constants[x as usize];
                    let b = constants[y as usize];
                    constants[d as usize] = a.zip(b).and_then(|(a, b)| match op {
                        Arithmetic::Add => a.checked_add(b),
                        Arithmetic::Sub => a.checked_sub(b),
                        _ => None,
                    });
                }
                _ => (),
            }
        }
        None
    }

    pub(super) fn position(self, i: i64) -> Option<usize> {
        let translated = match self {
            Self::Forward(delta) => i.checked_add(delta)?,
            Self::Backward(pivot) => pivot.checked_sub(i)?,
        };
        usize::try_from(translated).ok()
    }
}
