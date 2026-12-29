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
    Shared(Rc<Sequence>),
}

pub(in super::super) fn float_slice(words: &[i64]) -> Option<&[f64]> {
    let ptr = words.as_ptr().cast::<f64>();
    if !ptr.is_aligned() {
        return None;
    }
    // SAFETY: i64 and f64 are both eight bytes with no padding. Every
    // bit pattern is valid, and the native bit order matches from_bits.
    // The aligned slice shares the input's extent and immutable borrow.
    Some(unsafe { std::slice::from_raw_parts(ptr, words.len()) })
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

fn unpack(words: &[i64]) -> Run<Vec<f64>> {
    let mut values = buffer(words.len(), 1)?;
    values.extend(words.iter().map(|&bits| f64::from_bits(bits as u64)));
    Ok(values)
}

fn append_reals<'a>(out: &mut Vec<f64>, xs: impl Iterator<Item = &'a V>) -> Run<()> {
    for x in xs {
        out.push(match x.exact_real() {
            Some(v) => v,
            None => number(x.clone().scalar()?)?,
        });
    }
    Ok(())
}

// The shape and binary64 result type have already been checked. A list
// assembled from row views can copy each visible run into its final slot.
fn flatten(input: &V, rows: usize, width: usize) -> Run<Vec<f64>> {
    if let Some((_, words)) = input.real_rows() {
        return unpack(words);
    }
    let mut values = buffer(rows, width)?;
    for i in 0..rows {
        let row = input.at(i)?;
        if let V::List(skip, seq) = &row {
            let range = *skip as usize..seq.len();
            match seq.storage() {
                Sequence::Packed(data) if let Some((Base::Float, words)) = data.vector() => {
                    let xs = words.get(range).ok_or(Invalid)?;
                    values.extend(xs.iter().map(|&bits| f64::from_bits(bits as u64)));
                    continue;
                }
                Sequence::Flat(xs, _) => {
                    append_reals(&mut values, xs.range(range))?;
                    continue;
                }
                _ => (),
            }
        }
        for j in 0..width {
            values.push(number(row.at(j)?.scalar()?)?)
        }
    }
    Ok(values)
}

impl Column {
    // The caller checked the shape and provided exactly the visible words.
    // Only share when neither end of the allocation has been trimmed.
    fn packed(input: &V, words: &[i64]) -> Run<Self> {
        if let V::List(0, seq) = input
            && seq.full_floats().is_some()
        {
            return Ok(Self::Shared(seq.clone()));
        }
        Ok(Self::Float(unpack(words)?))
    }

    fn real_vector(input: &V) -> Run<Option<Self>> {
        let V::List(skip, seq) = input else {
            return Ok(None);
        };
        let range = *skip as usize..seq.len();
        // An empty list supplies no numeric evidence to Column::new.
        if range.is_empty() {
            return Ok(None);
        }
        let values = match seq.storage() {
            Sequence::Packed(data) => {
                let Some((Base::Float, words)) = data.vector() else {
                    return Ok(None);
                };
                return Self::packed(input, words.get(range).ok_or(Invalid)?).map(Some);
            }
            // A single float already fixes the whole column's representation.
            // Keep the ordinary rounding path for large integers and rationals.
            Sequence::Flat(xs, _) if matches!(xs.get(range.start), Some(V::Float(_))) => {
                let mut values = buffer(range.len(), 1)?;
                append_reals(&mut values, xs.range(range))?;
                values
            }
            _ => return Ok(None),
        };
        Ok(Some(Self::Float(values)))
    }

    fn stored_floats(&self) -> Option<&[f64]> {
        match self {
            Self::Float(xs) => Some(xs),
            Self::Shared(seq) => seq.full_floats(),
            Self::Exact(..) => None,
        }
    }

    fn floats(&self) -> Run<Cow<'_, [f64]>> {
        Ok(match self {
            Self::Exact(_, xs) => Cow::Owned(xs.iter().cloned().map(number).collect::<Run<_>>()?),
            _ => Cow::Borrowed(self.stored_floats().ok_or(Invalid)?),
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
            if let Some((width, words)) = input.real_rows()
                && !words.is_empty()
            {
                let data = Column::packed(input, words)?;
                return Ok(Self::pack(words.len() / width, Some(width), data));
            }
            let (m, n) = rect(input, "matrix rows have different lengths")?;
            // As for a vector, the first float fixes the result type.
            // Keep empty and all-exact matrices on the ordinary path.
            if m != 0 && n != 0 && matches!(input.at(0)?.at(0)?, V::Float(_)) {
                let values = flatten(input, m, n)?;
                return Ok(Self::pack(m, Some(n), Column::Float(values)));
            }
            (m, Some(n))
        } else {
            let rows = input.len()?;
            if let Some(data) = Column::real_vector(input)? {
                return Ok(Self::pack(rows, None, data));
            }
            (rows, None)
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

    // The caller has checked the callback assuming that every row is
    // already binary64 and each dot is finite. Validate both premises
    // while computing the private result. No row view escapes.
    pub(in super::super) fn dot_rows(&self, rows: &V) -> Option<(V, usize)> {
        if self.cols.is_some() {
            return None;
        }
        let xs = self.data.stored_floats()?;
        let V::List(skip, seq) = rows else {
            return None;
        };
        let n = seq.len() - *skip as usize;
        if n == 0
            || xs.is_empty()
            || !matches!(seq.storage(), Sequence::Flat(..) | Sequence::Packed(_))
        {
            return None;
        }
        let packed = |words: &[i64]| {
            kernel::dot_from(xs, words.iter().map(|&bits| f64::from_bits(bits as u64)))
        };
        let mut result = Vec::new();
        result.try_reserve_exact(n).ok()?;
        let mut push = |x: f64| x.is_finite().then(|| result.push(x.to_bits() as i64));
        if let Some((width, words)) = rows.real_rows() {
            if width != xs.len() {
                return None;
            }
            for row in words.chunks_exact(width) {
                push(packed(row))?;
            }
        } else {
            let Sequence::Flat(items, _) = seq.storage() else {
                return None;
            };
            // A flat list can itself contain packed views. Keep one
            // reusable buffer only for rows of individual VM values.
            let mut scratch = Vec::new();
            for row in items.range(*skip as usize..seq.len()) {
                let V::List(start, data) = row else {
                    return None;
                };
                let range = *start as usize..data.len();
                if range.len() != xs.len() {
                    return None;
                }
                match data.storage() {
                    Sequence::Packed(v) => {
                        let (Base::Float, words) = v.vector()? else {
                            return None;
                        };
                        push(packed(words.get(range)?))?;
                    }
                    Sequence::Flat(values, _) => {
                        scratch.clear();
                        scratch.try_reserve_exact(xs.len()).ok()?;
                        for v in values.range(range) {
                            let V::Float(bits) = v else { return None };
                            scratch.push(f64::from_bits(*bits));
                        }
                        push(kernel::dot(xs, &scratch))?;
                    }
                    _ => return None,
                }
            }
        }
        Some((V::packed(Base::Float, result, None), n))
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
        let mut factor = flatten(state, p, w)?;
        kernel::update(&mut factor, w, Cow::Owned(flatten(rows, m, w)?));
        let width = std::num::NonZeroUsize::new(w).ok_or(Invalid)?;
        let words = factor.into_iter().map(|x| x.to_bits() as i64).collect();
        Ok(V::packed(Base::Float, words, Some(width)))
    }

    pub(super) fn render(&self, out: &mut String) -> Run<()> {
        let floats = self.data.stored_floats();
        let row = |out: &mut String, i: usize, n: usize| -> Run<()> {
            out.push('[');
            for j in 0..n {
                if j != 0 {
                    out.push_str(", ")
                }
                let pos = i * n + j;
                match &self.data {
                    Column::Exact(_, xs) => write!(out, "{}", xs[pos]),
                    _ => write!(out, "{}", Value::float(floats.ok_or(Invalid)?[pos])),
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

#[test]
fn a_full_aligned_vector_shares_its_words_and_preserves_every_bit() {
    let bits = [i64::MIN, 1, 0x7ff0_0000_0000_0000, 0x7ff8_0000_0000_0042];
    let words = bits.to_vec();
    let ptr = words.as_ptr().cast::<f64>();
    let mut source = V::packed(Base::Float, words, None);
    let column = Column::real_vector(&source).unwrap().unwrap();
    let xs = column.stored_floats().unwrap();
    if ptr.is_aligned() {
        assert_eq!(xs.as_ptr(), ptr);
    }
    source.writable_words(Base::Float).unwrap().fill(0);
    assert!(xs.iter().map(|x| x.to_bits() as i64).eq(bits));
}

#[test]
fn a_dense_matrix_shares_a_complete_rectangle_and_releases_hidden_rows() {
    let words = vec![i64::MIN, 1, 2, 3, 4, 0x7ff8_0000_0000_0042];
    let ptr = words.as_ptr().cast::<f64>();
    let source = V::packed(Base::Float, words, std::num::NonZeroUsize::new(2));
    let V::Dense(matrix) = Array::build(&source, true).unwrap() else {
        panic!();
    };
    let xs = matrix.data.stored_floats().unwrap();
    assert_eq!((matrix.rows, matrix.cols), (3, Some(2)));
    if ptr.is_aligned() {
        assert_eq!(xs.as_ptr(), ptr);
    }
    assert_eq!(xs[0].to_bits(), (-0.0_f64).to_bits());
    assert_eq!(xs[5].to_bits(), 0x7ff8_0000_0000_0042);

    let V::List(_, owner) = source else { panic!() };
    let view = V::List(
        1,
        Rc::new(Sequence::Prefix {
            source: owner,
            end: 2,
        }),
    );
    let V::Dense(middle) = Array::build(&view, true).unwrap() else {
        panic!();
    };
    let row = middle.data.stored_floats().unwrap();
    assert_eq!((middle.rows, middle.cols), (1, Some(2)));
    assert!(row.iter().map(|x| x.to_bits()).eq([2, 3]));
    assert_ne!(row.as_ptr(), xs[2..].as_ptr());
}
