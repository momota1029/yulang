//! RowRotation.emit_eq. Two pure projections append to independent
//! lists. The coefficients need not form a normalized rotation.
use super::*;
use lists::{List, Op as L};

#[derive(Clone)]
pub(super) struct Plan {
    inputs: [usize; 2],
    weights: [Weight; 2],
    pub(super) outputs: [usize; 2],
}

#[derive(Clone, Copy, PartialEq)]
enum Weight {
    Literal(u64),
    Cell(usize),
}

impl Check<'_> {
    pub(super) fn rotation(
        &self,
        steps: &[Step],
        row: &[(usize, usize)],
        index: usize,
        bound: Bound,
        next: usize,
    ) -> Option<Plan> {
        let [(a, x), (b, y)] = *row else { return None };
        if steps.len() != 14 || !(self.private)(a) || !(self.private)(b) {
            return None;
        }
        let (first, second) = steps.split_at(7);
        let mut scratch = b;
        let mut output = |steps: &[Step], left, right, combine| {
            let [
                Step::List(old),
                Step::Eval(u),
                Step::Eval(v),
                Step::Eval(sum),
                Step::List(pack),
                Step::List(append),
                Step::Set { to, from },
            ] = steps
            else {
                return None;
            };
            if *to >= index
                || *to == x
                || *to == y
                || bound.depends_on(*to)
                || !matches!(old.op, L::Alias(i) if i == *to)
                || old.cast.is_some()
                || append.cast.is_some()
                || !matches!(pack.cast, None | Some(Base::Float))
                || !matches!(&pack.op, L::Pack(ids) | L::PackFloats(ids) if ids.as_slice() == [*sum])
                || !matches!(append.op, L::Append(i,j) if i == old.to && j == pack.to)
                || append.to != *from
                || !matches!(self.code(*sum)?, [I::Capture(l), I::Capture(r), I::Op(Op::Real(op)), I::Return]
                    if l == u && r == v && *op == combine)
                || ![u, v, sum].iter().all(|i| (self.private)(**i))
            {
                return None;
            }
            for id in [old.to, *u, *v, *sum, pack.to, append.to] {
                if id <= scratch || id >= next || !self.typed(id, Base::Float) {
                    return None;
                }
                scratch = id;
            }
            let factor = |id, item| match self.code(id)? {
                [
                    k,
                    I::Capture(i),
                    I::Op(Op::Real(Arithmetic::Mul)),
                    I::Return,
                ] if *i == item => match k {
                    I::Push(Value::Float(bits)) => Some(Weight::Literal(*bits)),
                    I::Capture(j) if *j < index && self.typed(*j, Base::Float) => {
                        Some(Weight::Cell(*j))
                    }
                    _ => None,
                },
                _ => None,
            };
            Some((*to, [factor(*u, left)?, factor(*v, right)?]))
        };
        let (top, weights) = output(first, a, b, Arithmetic::Add)?;
        let (bottom, other) = output(second, b, a, Arithmetic::Sub)?;
        if top == bottom
            || weights != other
            || weights
                .iter()
                .any(|w| matches!(w, Weight::Cell(i) if *i == top || *i == bottom))
            || ![a, b, x, y, top, bottom]
                .iter()
                .all(|&i| self.typed(i, Base::Float))
        {
            return None;
        }
        Some(Plan {
            inputs: [x, y],
            weights,
            outputs: [top, bottom],
        })
    }
}

impl Plan {
    // Verify the complete range before reading either row. Returning
    // None replays the normal loop, including its first failing index.
    pub(super) fn run(&self, cells: &[Slot], count: usize) -> Option<[List; 2]> {
        let list = |i: usize| match cells.get(i)? {
            Slot::List(xs) => Some(xs),
            _ => None,
        };
        let weight = |w| match w {
            Weight::Literal(bits) => Some(f64::from_bits(bits)),
            Weight::Cell(i) => cells.get(i)?.atom()?.value.real(),
        };
        let [x, y] = self.inputs;
        let [a, b] = self.outputs;
        let [c, s] = self.weights;
        let (x, y) = (list(x)?, list(y)?);
        if list(a)?.len() != 0 || list(b)?.len() != 0 || x.len() != count || y.len() != count {
            return None;
        }
        x.rotate(y, weight(c)?, weight(s)?)
    }
}
