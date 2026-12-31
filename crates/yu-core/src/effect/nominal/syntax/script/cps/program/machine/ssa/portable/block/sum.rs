//! A pure, straight-line step may translate the accumulator by a quadratic
//! in the index and a single floor quotient. Bound the original operations
//! before using a different evaluation order, including unused results.
use super::{Binary, Block, Body, Sink, Step, lanes, real::IntegerDivision, value::Progression};
use std::num::Wrapping;

mod moments;
mod transfer;

type Word = Wrapping<i64>;
// Coefficients in order 1, x, y, x², xy, y². For a closed sum x and y
// are the row index and the floor quotient. Ordered steps use the row itself.
type Terms = [Word; 6];

#[derive(Clone, Copy, Default)]
struct Form {
    // Either the offset on its own or the old accumulator plus the offset.
    carried: bool,
    bound: i64,
    offset: Terms,
}

impl Block {
    fn sum(&self, columns: [Progression; 2], len: usize, values: &[i64], seed: i64) -> Option<i64> {
        let (Body::Linear(steps), Sink::One(acc)) = (&self.body, &self.sink) else {
            return None;
        };
        if steps.last()?.dst != *acc
            || !(1..=lanes::MAX_CELLS).contains(&len)
            || steps.iter().any(|s| matches!(s.op, Binary::Divide(_)))
        {
            return None;
        }
        let n = len as i64;
        let (rows, quotient) = basis(columns, n)?;
        let inputs = Inputs {
            acc: *acc,
            pair: self.pair,
            rows,
            values,
            predicate: None,
        };
        let change = inputs.change(steps, *acc)?;
        check(n, seed, change.delta.bound, change.peak)?;
        let sums = moments::sums(n as u64, quotient)?;
        let mut total = Wrapping(seed);
        for (coefficient, sum) in change.delta.offset.into_iter().zip(sums) {
            total += coefficient * sum;
        }
        Some(total.0)
    }
}

// Only the final instruction can write the accumulator, and then only
// because Block::bind redirected its result to the carried slot.
struct Inputs<'a> {
    acc: u8,
    pair: [u8; 2],
    rows: [Form; 2],
    values: &'a [i64],
    predicate: Option<u8>,
}

struct Change {
    delta: Form,
    peak: i64,
}

impl Inputs<'_> {
    fn change(&self, steps: &[Step], output: u8) -> Option<Change> {
        let mut peak = 0;
        let mut results = [Form::default(); super::MAX_STEPS];
        let read = |id, prefix: &[Step], results: &[Form]| {
            if let Some(pos) = prefix.iter().position(|s| s.dst == id) {
                return Some(results[pos]);
            }
            if id == self.acc {
                return Some(Form {
                    carried: true,
                    ..Form::default()
                });
            }
            if let Some(pos) = self.pair.iter().position(|&slot| slot == id) {
                return Some(self.rows[pos]);
            }
            // The comparison writes this slot on every iteration.
            if self.predicate == Some(id) {
                return None;
            }
            Form::constant(*self.values.get(id as usize)?)
        };
        for (i, step) in steps.iter().enumerate() {
            let arg = |slot| read(slot, &steps[..i], &results);
            let result = arg(step.x)?.combine(step.op, arg(step.y)?)?;
            if result.carried {
                peak = peak.max(result.bound);
            }
            results[i] = result;
        }
        let delta = read(output, steps, &results)?;
        delta.carried.then_some(Change { delta, peak })
    }
}

fn check(n: i64, seed: i64, delta: i64, peak: i64) -> Option<()> {
    // Each previous translation adds at most delta in magnitude.
    // An optional truncating division cannot increase it. Include every
    // intermediate of the current step, even when its value is discarded.
    seed.checked_abs()?
        .checked_add((n - 1).checked_mul(delta)?)?
        .checked_add(peak)?;
    Some(())
}

impl Form {
    fn constant(x: i64) -> Option<Self> {
        let mut form = Self {
            bound: x.checked_abs()?,
            ..Self::default()
        };
        form.offset[0] = Wrapping(x);
        Some(form)
    }

    fn combine(self, op: Binary, rhs: Self) -> Option<Self> {
        let (a, b) = (self.offset, rhs.offset);
        let (bound, offset) = match op {
            Binary::Add if !(self.carried && rhs.carried) => (
                self.bound.checked_add(rhs.bound)?,
                std::array::from_fn(|i| a[i] + b[i]),
            ),
            Binary::Sub if !rhs.carried => (
                self.bound.checked_add(rhs.bound)?,
                std::array::from_fn(|i| a[i] - b[i]),
            ),
            Binary::Mul if !self.carried && !rhs.carried => {
                (self.bound.checked_mul(rhs.bound)?, product(a, b)?)
            }
            _ => return None,
        };
        Some(Self {
            carried: self.carried || rhs.carried,
            bound,
            offset,
        })
    }
}

fn product(a: Terms, b: Terms) -> Option<Terms> {
    let zero = Wrapping(0);
    if a[1..] == [zero; 5] {
        return Some(b.map(|v| v * a[0]));
    }
    if b[1..] == [zero; 5] {
        return Some(a.map(|v| v * b[0]));
    }
    if a[3..] != [zero; 3] || b[3..] != [zero; 3] {
        return None;
    }
    Some([
        a[0] * b[0],
        a[0] * b[1] + a[1] * b[0],
        a[0] * b[2] + a[2] * b[0],
        a[1] * b[1],
        a[1] * b[2] + a[2] * b[1],
        a[2] * b[2],
    ])
}

type Quotient = (u64, u64, u64);

fn last(f: Progression, n: i64) -> i64 {
    f.first.wrapping_add(f.step.wrapping_mul(n - 1))
}

fn bound(f: Progression, n: i64) -> Option<i64> {
    let magnitude = f.first.unsigned_abs().max(last(f, n).unsigned_abs());
    let bound = match f.division {
        None => magnitude,
        Some((IntegerDivision::Quotient, d)) => magnitude.checked_div(d.unsigned_abs())?,
        Some((IntegerDivision::Remainder, d)) => magnitude.min(d.unsigned_abs().checked_sub(1)?),
    };
    bound.try_into().ok()
}

// Choose a common orientation in which the divided numerator has a
// nonnegative, nondecreasing magnitude. Reversal is only used for the
// final sum. All prefix checks use bounds valid in the original order.
fn basis(fields: [Progression; 2], n: i64) -> Option<([Form; 2], Option<Quotient>)> {
    let reverse = fields
        .iter()
        .any(|&f| f.division.is_some() && f.first.unsigned_abs() > last(f, n).unsigned_abs());
    let mut quotient = None;
    let mut rows = [Form::default(); 2];
    for (row, f) in rows.iter_mut().zip(fields) {
        let (mut start, mut end, mut step) = (f.first, last(f, n), Wrapping(f.step));
        if reverse {
            std::mem::swap(&mut start, &mut end);
            step = -step;
        }
        row.offset[0] = Wrapping(start);
        row.offset[1] = step;
        row.bound = bound(f, n)?;
        let Some((op, d)) = f.division else {
            continue;
        };
        if quotient.is_some() || (start < 0 && end > 0) || (start > 0 && end < 0) {
            return None;
        }
        let m = d.unsigned_abs();
        quotient = Some((step.0.unsigned_abs(), start.unsigned_abs(), m));
        let sign = Wrapping(if end < 0 { -1 } else { 1 });
        match op {
            IntegerDivision::Quotient => {
                row.offset = [Wrapping(0); 6];
                row.offset[2] = sign * Wrapping(d.signum());
            }
            IntegerDivision::Remainder => {
                row.offset[2] = -sign * Wrapping(m as i64);
            }
        }
    }
    Some((rows, quotient))
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod ordered_tests;
