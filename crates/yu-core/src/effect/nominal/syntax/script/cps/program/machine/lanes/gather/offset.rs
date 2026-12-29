//! Only a translation of the current row or a subtraction from a
//! fixed integer. Resolve captures for this invocation alone.
use super::super::Arithmetic;
use super::super::real::{Op, Plan, SLOTS};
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

// The checked roots are subscripts whose positions were validated on
// every row. Offset::derived admits only immutable inputs, the item,
// integer literals and successful additions/subtractions in their
// dependencies. Keep every operation with another consumer, including
// guards, outputs and both sides of joins (ShiftedIndices.checked_only).
pub(super) fn unused(plan: &Plan, mut checked: u64) -> u64 {
    const {
        assert!(SLOTS <= u64::BITS as usize);
    }
    if checked == 0 {
        return 0;
    }
    let mut used = plan.outputs.iter().fold(0_u64, |set, &x| set | (1 << x));
    let mut skip = 0;
    for &op in plan.ops.iter().rev() {
        match op {
            Op::Binary(d, Arithmetic::Add | Arithmetic::Sub, x, y)
                if checked & !used & (1 << d) != 0 =>
            {
                skip |= 1 << d;
                checked |= (1 << x) | (1 << y);
            }
            Op::Binary(_, _, x, y) | Op::DivideInt(_, _, x, y) => used |= (1 << x) | (1 << y),
            Op::Copy(_, x) | Op::Cast(_, x, _) | Op::Not(_, x) | Op::Unless(x, _) => used |= 1 << x,
            Op::Jump(_)
            | Op::Call(_)
            | Op::Stop
            | Op::Literal(..)
            | Op::Integer(..)
            | Op::Bit(..) => (),
        }
    }
    skip
}

#[test]
fn omit_only_the_arithmetic_of_a_validated_subscript() {
    let mut plan = Plan {
        ops: Box::new([
            Op::Integer(2, 1),
            Op::Binary(3, Arithmetic::Sub, 1, 2),
            Op::Binary(4, Arithmetic::Sub, 3, 0),
            Op::Binary(5, Arithmetic::Add, 0, 2),
        ]),
        outputs: Box::new([6]),
        tuple: false,
    };
    let subscript = 1 << 4;
    // Independent arithmetic remains checked, even on a dead arm.
    assert_eq!(unused(&plan, subscript), (1 << 3) | subscript);
    plan.outputs[0] = 4;
    assert_eq!(unused(&plan, subscript), 0);
    plan.outputs[0] = 3;
    assert_eq!(unused(&plan, subscript), subscript);
    plan.outputs[0] = 6;
    plan.ops[3] = Op::Copy(5, 4);
    assert_eq!(unused(&plan, subscript), 0);
}
