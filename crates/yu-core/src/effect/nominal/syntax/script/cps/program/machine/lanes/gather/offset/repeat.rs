//! Remember integer addresses only. Neither the input sequence nor its
//! contents are part of this table. A machine owns and drops all entries.
use super::super::{gather, portable};
use super::{Expression, IntegerDivision, inputs};

// At most 512 KiB of positions, plus one expression per input column.
const WORDS: usize = 1 << 16;

#[derive(Default)]
pub(in super::super::super) struct Positions {
    last: Vec<Option<Read>>,
    used: usize,
}

struct Read {
    expression: Box<Expression>,
    n: usize,
    indices: Vec<i64>,
}

impl Positions {
    pub(in super::super) fn read(
        &mut self,
        scratch: &mut portable::Workspace,
        mut expr: Box<Expression>,
        column: usize,
        lo: i64,
        n: usize,
        xs: &[i64],
    ) -> Option<(usize, Vec<i64>)> {
        if n > WORDS || column >= inputs::LIMIT {
            return expr.gather(scratch, lo, n, xs, None);
        }
        // Normalize all result slots with the first item. Equality then
        // includes the range origin, all constants (including captures
        // and unrolled loop variables), the slots and every instruction.
        expr.eval(lo)?;
        if self.last.len() <= column {
            self.last.resize_with(column + 1, || None);
        }
        let cell = &mut self.last[column];
        let repeated = cell
            .as_ref()
            .is_some_and(|r| r.n == n && r.expression == expr);
        if repeated
            && let Some(r) = cell
            && !r.indices.is_empty()
        {
            let first = usize::try_from(*r.indices.first()?).ok()?;
            let mut data = Vec::new();
            data.try_reserve_exact(n).ok()?;
            // Check even the last position against this invocation's
            // view, which can be shorter or have a different offset.
            gather(&mut data, &r.indices, |i| {
                xs.get(usize::try_from(i).ok()?).copied()
            })?;
            return Some((first, data));
        }
        if let Some(old) = cell.take() {
            self.used -= old.indices.len();
        }
        // A one-off expression never allocates an index array. Publish
        // only after every operation and source lookup has succeeded.
        let mut indices = Vec::new();
        let record = repeated && self.used + n <= WORDS && indices.try_reserve_exact(n).is_ok();
        let answer = expr.gather(scratch, lo, n, xs, record.then_some(&mut indices))?;
        self.used += indices.len();
        *cell = Some(Read {
            expression: expr,
            n,
            indices,
        });
        Some(answer)
    }
}

// Nonnegative consecutive items and a positive divisor. Quotients
// repeat in contiguous runs, remainders in equal cycles.
pub(in super::super) fn divided(
    op: IntegerDivision,
    divisor: i64,
    lo: i64,
    n: usize,
    xs: &[i64],
) -> Option<(usize, Vec<i64>)> {
    let last = lo.checked_add(i64::try_from(n.checked_sub(1)?).ok()?)?;
    let d = usize::try_from(divisor).ok()?;
    let start = usize::try_from(op.checked(lo, divisor)?).ok()?;
    let skip = usize::try_from(lo % divisor).ok()?;
    let mut out = Vec::new();
    out.try_reserve_exact(n).ok()?;
    match op {
        IntegerDivision::Remainder => {
            let head = n.min(d - skip);
            out.extend_from_slice(xs.get(skip..skip + head)?);
            out.extend_from_slice(xs.get(..n.min(d) - head)?);
            while out.len() < n {
                out.extend_from_within(..out.len().min(n - out.len()));
            }
        }
        IntegerDivision::Quotient => {
            let end = usize::try_from(last / divisor).ok()?;
            let items = xs.get(start..=end)?;
            if d == 1 {
                out.extend_from_slice(items);
            } else {
                let mut count = d - skip;
                for &x in items {
                    out.resize(n.min(out.len().saturating_add(count)), x);
                    count = d;
                }
            }
        }
    }
    Some((start, out))
}

#[cfg(test)]
mod tests;
