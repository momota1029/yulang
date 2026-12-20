//! §4b.2–3. Check dimensions before reading any elements, including when
//! a dimension is zero. One VM instruction handles the entire operation.
use super::*;
mod float;
mod qr;
use crate::recursive::branch::{Arithmetic, Op as Scalar};

#[derive(Clone, Copy)]
pub(crate) struct Operand {
    pub data: usize,
    pub rows: Option<usize>,
}

#[derive(Clone, Copy)]
pub(crate) enum Linear {
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy)]
pub(crate) enum Dense {
    Build(Operand),
    Widths(usize, usize),
    Binary(Linear, Operand, Operand),
    Dot(usize, usize),
    QrUpdate(Operand, Operand),
}

#[derive(Clone)]
pub(crate) struct Kernel {
    op: Dense,
    base: Base,
}

impl From<Dense> for Op {
    fn from(op: Dense) -> Self {
        Self::Dense(Box::new(Kernel {
            op,
            base: Base::Int,
        }))
    }
}

impl Kernel {
    pub(super) fn prepare(
        &mut self,
        out: Union,
        sequence: bool,
        mask: &impl Fn(usize) -> Option<Union>,
        list: &impl Fn(usize) -> bool,
    ) -> bool {
        let int = Union::atom(Base::Int);
        let width = |i| list(i) && mask(i).is_some_and(|m| m.subset(int));
        let numeric = |i| {
            list(i)
                && mask(i).is_some_and(|m| {
                    m.subset(Union::atom(Base::Float).downward()) && m.is_subtype_of(out)
                })
        };
        let operand = |v: Operand| numeric(v.data) && v.rows.is_none_or(width);
        self.base = match out.canonical() {
            Union::NEVER => Base::Int,
            u => match u.sole_atom() {
                Some(b @ (Base::Int | Base::Rat | Base::Float)) => b,
                _ => return false,
            },
        };
        match self.op {
            Dense::Build(v) => sequence && operand(v),
            Dense::Widths(a, b) => sequence && int.subset(out) && width(a) && width(b),
            Dense::QrUpdate(a, b) => {
                sequence
                    && out == Union::atom(Base::Float)
                    && a.rows.is_some()
                    && b.rows.is_some()
                    && operand(a)
                    && operand(b)
            }
            Dense::Dot(a, b) => !sequence && numeric(a) && numeric(b),
            Dense::Binary(op, a, b) => {
                sequence
                    && operand(a)
                    && operand(b)
                    && match op {
                        Linear::Mul => a.rows.is_some(),
                        _ => a.rows.is_some() == b.rows.is_some(),
                    }
            }
        }
    }

    pub(super) fn run<'a>(
        &self,
        list: impl Fn(usize) -> Option<&'a List>,
        walks: &mut Walks,
        slot: usize,
    ) -> Option<Exit<Slot>> {
        let shape = |v: Operand| -> Option<(usize, usize)> {
            match v.rows {
                Some(r) => Some((list(r)?.len(), width(list(r)?)?)),
                None => Some((list(v.data)?.len(), 1)),
            }
        };
        let fail = || Some(Exit::Abort("incompatible dimensions".into()));
        let values = match self.op {
            Dense::Build(v) => {
                let data = list(v.data)?;
                if let Some(r) = v.rows {
                    let rows = list(r)?;
                    let n = width(rows)?;
                    if !rows.slice().iter().all(|x| size(x) == Some(n)) {
                        return Some(Exit::Abort("matrix rows have different lengths".into()));
                    }
                    if rows.len().checked_mul(n)? != data.len() {
                        return None;
                    }
                }
                if self.base == Base::Int {
                    return Some(Exit::Return(Slot::List(data.flat_column())));
                }
                if self.base == Base::Float {
                    return Some(Exit::Return(Slot::List(walks.vector(slot, data)?)));
                }
                data.slice();
                return Some(Exit::Return(Slot::List(data.clone().convert(self.base)?)));
            }
            Dense::Widths(left, right) => {
                let n = width(list(right)?)?;
                vec![Value::Num(n.into()); list(left)?.len()]
            }
            Dense::QrUpdate(a, b) => {
                return qr::run(list(a.rows?)?, list(a.data)?, list(b.rows?)?, list(b.data)?);
            }
            Dense::Dot(x, y) => {
                let (a, b) = (list(x)?, list(y)?);
                if a.len() != b.len() {
                    return fail();
                }
                let v = if self.base == Base::Float {
                    float::dot(a, b)?
                } else {
                    inner(self.base, a.slice(), b.slice().iter())?
                };
                return Some(Exit::Return(Slot::scalar(v)));
            }
            Dense::Binary(op, x, y) => {
                let ((m, k), (h, n)) = (shape(x)?, shape(y)?);
                let (a, b) = (list(x.data)?, list(y.data)?);
                match op {
                    Linear::Add | Linear::Sub => {
                        if (m, k) != (h, n) {
                            return fail();
                        }
                        if self.base == Base::Float {
                            return Some(Exit::Return(Slot::List(float::pointwise(op, a, b)?)));
                        }
                        let (a, b) = (a.slice(), b.slice());
                        let op = if matches!(op, Linear::Add) {
                            Arithmetic::Add
                        } else {
                            Arithmetic::Sub
                        };
                        let scalar = operator(self.base, op)?;
                        a.iter()
                            .zip(b)
                            .map(|(x, y)| binary(scalar, x, y))
                            .collect::<Option<_>>()?
                    }
                    Linear::Mul => {
                        if k != h {
                            return fail();
                        }
                        let count = m.checked_mul(n)?;
                        if self.base == Base::Float {
                            let mut values = Vec::new();
                            if values.try_reserve_exact(count).is_err() {
                                return Some(Exit::Abort("matrix result too large".into()));
                            }
                            values.resize(count, 0.0);
                            float::product(&mut values, &a.as_floats()?, &b.as_floats()?, k, n);
                            return Some(Exit::Return(Slot::List(List::floats(values))));
                        }
                        let (a, b) = (a.slice(), b.slice());
                        let mut values = Vec::new();
                        if values.try_reserve_exact(count).is_err() {
                            return Some(Exit::Abort("matrix result too large".into()));
                        }
                        for i in 0..m {
                            let row = a.get(i * k..(i + 1) * k)?;
                            for j in 0..n {
                                values.push(inner(self.base, row, b.iter().skip(j).step_by(n))?);
                            }
                        }
                        values
                    }
                }
            }
        };
        Some(Exit::Return(Slot::List(List::leaf(values))))
    }
}

fn size(x: &Value) -> Option<usize> {
    let Value::Num(n) = x else { return None };
    n.try_into().ok()
}

fn width(rows: &List) -> Option<usize> {
    rows.slice().first().map_or(Some(0), size)
}

fn operator(base: Base, op: Arithmetic) -> Option<Scalar> {
    Some(match base {
        Base::Int => match op {
            Arithmetic::Add => Scalar::Add,
            Arithmetic::Sub => Scalar::Sub,
            Arithmetic::Mul => Scalar::Mul,
            _ => return None,
        },
        Base::Rat => Scalar::Rational(op),
        Base::Float => Scalar::Real(op),
        _ => return None,
    })
}

fn binary(op: Scalar, x: &Value, y: &Value) -> Option<Value> {
    let Exit::Return(v) = op.borrowed(x, y)? else {
        return None;
    };
    Some(v)
}

fn inner<'a>(base: Base, row: &[Value], other: impl Iterator<Item = &'a Value>) -> Option<Value> {
    let mut sum = Value::Num(0.into()).convert(base)?;
    let add = operator(base, Arithmetic::Add)?;
    let mul = operator(base, Arithmetic::Mul)?;
    for (x, y) in row.iter().zip(other) {
        sum = binary(add, &sum, &binary(mul, x, y)?)?;
    }
    Some(sum)
}
