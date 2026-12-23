//! §4b.2–3. Dimensions survive even if the column has no elements.
//! Dense arithmetic consumes borrowed columns. A packet can retain
//! either input across any number of resumes.
use super::*;
use crate::recursive::branch::dense as kernel;
use std::{borrow::Cow, fmt::Write};

pub(in super::super) struct Array {
    // A vector is an m x 1 operand, distinct from an m x 1 matrix.
    rows: usize,
    cols: Option<usize>,
    data: Column,
}

enum Column {
    Exact(Base, Vec<Value>),
    Float(Vec<f64>),
}

fn number(x: Value) -> Run<f64> {
    let Value::Float(bits) = x.convert(Base::Float).ok_or(Invalid)? else {
        return Err(Invalid);
    };
    Ok(f64::from_bits(bits))
}

fn error(s: &'static str) -> RuntimeError {
    RuntimeError::Abort(s.into())
}
fn dimensions() -> RuntimeError {
    error("incompatible dimensions")
}

fn rect(x: &V, message: &'static str) -> Run<(usize, usize)> {
    if let Some((width, words)) = x.real_rows()
        && !words.is_empty()
    {
        return Ok((words.len() / width, width));
    }
    let rows = x.len()?;
    let width = if rows == 0 { 0 } else { x.at(0)?.len()? };
    for i in 1..rows {
        if x.at(i)?.len()? != width {
            return Err(error(message));
        }
    }
    Ok((rows, width))
}

fn buffer<T>(m: usize, n: usize) -> Run<Vec<T>> {
    let fail = || error("matrix result too large");
    let mut v = Vec::new();
    v.try_reserve_exact(m.checked_mul(n).ok_or_else(fail)?)
        .map_err(|_| fail())?;
    Ok(v)
}

impl Column {
    fn floats(&self) -> Run<Cow<'_, [f64]>> {
        Ok(match self {
            Self::Float(xs) => Cow::Borrowed(xs),
            Self::Exact(_, xs) => Cow::Owned(xs.iter().cloned().map(number).collect::<Run<_>>()?),
        })
    }

    fn exact<'a>(&'a self, other: &'a Self) -> Option<(Base, &'a [Value], &'a [Value])> {
        if let (Self::Exact(a, x), Self::Exact(b, y)) = (self, other) {
            let base = if *a == Base::Rat || *b == Base::Rat {
                Base::Rat
            } else {
                Base::Int
            };
            Some((base, x, y))
        } else {
            None
        }
    }

    fn new(mut xs: Vec<Value>) -> Run<Self> {
        let mut base = Base::Int;
        for v in &xs {
            match v {
                Value::Float(_) => {
                    return Ok(Self::Float(xs.into_iter().map(number).collect::<Run<_>>()?));
                }
                Value::Num(_) => (),
                Value::Rat(_) => base = Base::Rat,
                _ => return Err(Invalid),
            }
        }
        if base == Base::Rat {
            xs = xs
                .into_iter()
                .map(|v| v.convert(base).ok_or(Invalid))
                .collect::<Run<_>>()?;
        }
        Ok(Self::Exact(base, xs))
    }
}

impl Array {
    fn pack(rows: usize, cols: Option<usize>, data: Column) -> V {
        V::Dense(Rc::new(Self { rows, cols, data }))
    }

    pub(in super::super) fn build(input: &V, matrix: bool) -> Run<V> {
        let (rows, cols) = if matrix {
            let (m, n) = rect(input, "matrix rows have different lengths")?;
            (m, Some(n))
        } else {
            (input.len()?, None)
        };
        let mut data = buffer(rows, cols.unwrap_or(1))?;
        let mut extend = |row: &V| -> Run<()> {
            for j in 0..row.len()? {
                data.push(row.at(j)?.scalar()?)
            }
            Ok(())
        };
        if matrix {
            for i in 0..rows {
                extend(&input.at(i)?)?;
            }
        } else {
            extend(input)?;
        }
        Ok(Self::pack(rows, cols, Column::new(data)?))
    }

    pub(super) fn widen(self: Rc<Self>, target: Base) -> Run<V> {
        let data = match (&self.data, target) {
            (Column::Exact(_, xs), Base::Float) => {
                Column::Float(xs.iter().cloned().map(number).collect::<Run<_>>()?)
            }
            (Column::Exact(Base::Int, xs), Base::Rat) => Column::Exact(
                Base::Rat,
                xs.iter()
                    .cloned()
                    .map(|v| v.convert(target).ok_or(Invalid))
                    .collect::<Run<_>>()?,
            ),
            _ => return Ok(V::Dense(self)),
        };
        Ok(Self::pack(self.rows, self.cols, data))
    }

    pub(in super::super) fn dot(&self, b: &Self) -> Run<V> {
        if self.cols.is_some() || b.cols.is_some() {
            return Err(Invalid);
        }
        if self.rows != b.rows {
            return Err(dimensions());
        }
        let value = if let Some((t, x, y)) = self.data.exact(&b.data) {
            kernel::inner(t, x, y.iter()).ok_or(Invalid)?
        } else {
            Value::float(kernel::dot(&self.data.floats()?, &b.data.floats()?))
        };
        Ok(V::pack(value))
    }

    pub(super) fn binary(&self, op: Arithmetic, b: &Self) -> Run<V> {
        let m = self.rows;
        let data = match op {
            Arithmetic::Add | Arithmetic::Sub => {
                if m != b.rows || self.cols != b.cols {
                    return Err(dimensions());
                }
                if let Some((t, x, y)) = self.data.exact(&b.data) {
                    let f = kernel::operator(t, op).ok_or(Invalid)?;
                    let out = x
                        .iter()
                        .zip(y)
                        .map(|(a, b)| kernel::binary(f, a, b).ok_or(Invalid))
                        .collect::<Run<_>>()?;
                    Column::Exact(t, out)
                } else {
                    let f = if op == Arithmetic::Add {
                        kernel::Linear::Add
                    } else {
                        kernel::Linear::Sub
                    };
                    Column::Float(kernel::pointwise(
                        f,
                        &self.data.floats()?,
                        &b.data.floats()?,
                    ))
                }
            }
            Arithmetic::Mul => {
                let k = self.cols.ok_or(Invalid)?;
                if k != b.rows {
                    return Err(dimensions());
                }
                let n = b.cols.unwrap_or(1);
                if let Some((t, x, y)) = self.data.exact(&b.data) {
                    let mut out = buffer(m, n)?;
                    for i in 0..m {
                        let row = &x[i * k..(i + 1) * k];
                        for j in 0..n {
                            out.push(
                                kernel::inner(t, row, y.iter().skip(j).step_by(n))
                                    .ok_or(Invalid)?,
                            );
                        }
                    }
                    Column::Exact(t, out)
                } else {
                    let mut out = buffer(m, n)?;
                    out.resize(m * n, 0.0);
                    kernel::product(&mut out, &self.data.floats()?, &b.data.floats()?, k, n);
                    Column::Float(out)
                }
            }
            _ => return Err(Invalid),
        };
        Ok(Self::pack(m, b.cols, data))
    }

    pub(in super::super) fn qr(state: &V, rows: &V) -> Run<V> {
        const BAD: &str = "incompatible QR dimensions";
        let (p, w) = rect(state, BAD)?;
        let (m, n) = rect(rows, BAD)?;
        if w < p || (m != 0 && (p == 0 || w != n)) {
            return Err(error(BAD));
        }
        if p == 0 {
            return Ok(V::list(VecDeque::new(), Elements::Plain));
        }
        let flatten = |a: &V, len: usize| -> Run<Vec<f64>> {
            let mut values = buffer(len, w)?;
            if let Some((_, words)) = a.real_rows() {
                values.extend(words.iter().map(|&bits| f64::from_bits(bits as u64)));
                return Ok(values);
            }
            for i in 0..len {
                let row = a.at(i)?;
                for j in 0..w {
                    values.push(number(row.at(j)?.scalar()?)?)
                }
            }
            Ok(values)
        };
        let mut factor = flatten(state, p)?;
        kernel::update(&mut factor, w, Cow::Owned(flatten(rows, m)?));
        let result = factor
            .chunks_exact(w)
            .map(|row| {
                V::list(
                    row.iter().map(|&x| V::pack(Value::float(x))).collect(),
                    Elements::Numbers(Base::Float),
                )
            })
            .collect();
        Ok(V::list(result, Elements::Plain))
    }

    pub(super) fn render(&self, out: &mut String) -> Run<()> {
        let row = |out: &mut String, i: usize, n: usize| -> Run<()> {
            out.push('[');
            for j in 0..n {
                if j != 0 {
                    out.push_str(", ")
                }
                let pos = i * n + j;
                match &self.data {
                    Column::Exact(_, xs) => write!(out, "{}", xs[pos]),
                    Column::Float(xs) => write!(out, "{}", Value::float(xs[pos])),
                }
                .map_err(|_| Invalid)?;
            }
            out.push(']');
            Ok(())
        };
        if let Some(n) = self.cols {
            out.push_str("mat [");
            for i in 0..self.rows {
                if i != 0 {
                    out.push_str(", ")
                }
                row(out, i, n)?;
            }
            out.push(']');
        } else {
            out.push_str("vec ");
            row(out, 0, self.rows)?;
        }
        Ok(())
    }
}
