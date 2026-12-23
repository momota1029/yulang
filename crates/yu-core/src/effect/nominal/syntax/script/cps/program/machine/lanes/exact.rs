//! Facts about fully materialized, immutable columns, local to one VM.
//! An entry identifies the allocation, not a name or a sample of rows.
//! A miss always means executing the ordinary numeric instructions.
use super::*;
mod algebra;
mod evaluate;
mod interval;
mod terms;
use algebra::{Bound, Form};
use std::{collections::VecDeque, rc::Weak};
use terms::{Term, Terms};

#[derive(Default)]
pub(super) struct Columns(VecDeque<Entry>);

struct Entry {
    owner: Weak<value::Sequence>,
    summary: Summary,
}

enum Summary {
    Exact(Series),
    Finite(interval::Range),
}

#[derive(Clone, Copy)]
struct Piece {
    end: usize,
    value: Form,
    positive_zero: bool,
}

pub(super) struct Series(Vec<Piece>);

const LIMIT: usize = 8;
const ZERO: [Bound; MAX_FIELDS] = [Bound::ZERO; MAX_FIELDS];

impl Columns {
    /// Try to describe the entire output exactly. The actual
    /// result, including the already completed prefix, stays in use.
    pub(super) fn describe(
        &self,
        code: &Kernel,
        grid: &Grid,
        env: &[i64; real::SLOTS],
        values: &[i64],
    ) -> Option<Series> {
        let prefix = values.len();
        if code.fold
            || code.result() != Kind::Real
            || code.mask().is_some()
            || grid.height != 1
            || prefix > real::SLOTS
        {
            return None;
        }
        let len = grid.width.checked_add(prefix)?;
        if len > MAX_CELLS {
            return None;
        }
        let mut pieces = Vec::new();
        let mut start = 0;
        while start < len {
            if pieces.len() == LIMIT {
                return None;
            }
            let mut end = len;
            let facts = self.evaluate(&code.nodes, 0, grid, env, prefix, start, &mut end)?;
            let value = facts.number(code.outputs[0])?;
            if !value.independent() {
                return None;
            }
            // Earlier scalar steps may have used other conversions.
            // Facts have no zero sign, so numeric equality suffices.
            for i in start..prefix.min(end) {
                let bits = value.total(i, i + 1)?.bits()?;
                if f64::from_bits(bits as u64) != f64::from_bits(values[i] as u64) {
                    return None;
                }
            }
            pieces.push(Piece {
                end,
                value,
                positive_zero: facts.positive_zero(code.outputs[0]),
            });
            start = end;
        }
        Some(Series(pieces))
    }

    // The final primitive may round, even if both of its inputs are
    // affine and all preceding instructions are exact on the full grid.
    // Use indices relative to the unprocessed suffix, never its prefix.
    pub(super) fn operands(
        &self,
        code: &Kernel,
        grid: &Grid,
        env: &[i64; real::SLOTS],
    ) -> Option<(Arithmetic, impl ExactSizeIterator<Item = (i64, i64)>)> {
        if code.fold
            || code.mask().is_some()
            || code.result() != Kind::Real
            || grid.height != 1
            || !(1..=MAX_CELLS).contains(&grid.width)
            || !matches!(grid.cols, Axis::Range(_))
            || !grid.columns.is_empty()
        {
            return None;
        }
        let (last, earlier) = code.nodes.split_last()?;
        let Expr::Binary(op, x, y) = last.op else {
            return None;
        };
        if code.outputs[0] as usize != earlier.len() {
            return None;
        }
        let mut end = grid.width;
        let facts = self.evaluate(earlier, 0, grid, env, 0, 0, &mut end)?;
        if end != grid.width {
            return None;
        }
        let line = |i| facts.number(i)?.line(0, end, facts.positive_zero(i));
        let (a, b) = line(x)?;
        let (c, d) = line(y)?;
        let inputs = (0..i32::try_from(end).ok()?).map(move |i| {
            let i = f64::from(i);
            ((a + b * i).to_bits() as i64, (c + d * i).to_bits() as i64)
        });
        Some((op, inputs))
    }

    pub(super) fn record(
        &mut self,
        result: &V,
        series: Option<Series>,
        code: &Kernel,
        grid: &Grid,
        env: &[i64; real::SLOTS],
    ) -> Option<()> {
        let V::List(0, owner) = result else {
            return None;
        };
        let (Source::Reals(xs), len) = Source::from(result)? else {
            return None;
        };
        let summary = match series {
            Some(s) if s.0.last()?.end == len => Summary::Exact(s),
            None if code.mask().is_none() && len <= MAX_CELLS => {
                let prefix = len.checked_sub(grid.width)?;
                if prefix > real::SLOTS {
                    return None;
                }
                Summary::Finite(self.enclose(code, grid, env, &xs[..prefix])?)
            }
            _ => return None,
        };
        self.0.retain(|e| e.owner.strong_count() != 0);
        if self.0.len() == LIMIT {
            self.0.pop_front();
        }
        self.0.push_back(Entry {
            owner: Rc::downgrade(owner),
            summary,
        });
        Some(())
    }

    pub(super) fn fold(
        &self,
        code: &Kernel,
        grid: &Grid,
        env: &[i64; real::SLOTS],
        mut state: State,
    ) -> Option<State> {
        if !code.fold || grid.height != 1 || !(1..=MAX_CELLS).contains(&grid.width) {
            return None;
        }
        if code.carried() == 1
            && let Some(word) = self.invariant(code, grid, env, state[0])
        {
            state[0] = word;
            return Some(state);
        }
        if code.nodes[..code.carried()]
            .iter()
            .any(|n| n.kind != Kind::Real)
        {
            return None;
        }
        let mut start = 0;
        for _ in 0..LIMIT {
            let mut end = grid.width;
            let facts =
                self.evaluate(&code.nodes, code.carried(), grid, env, 0, start, &mut end)?;
            state = facts.advance(code, state, start, end)?;
            if end == grid.width {
                return Some(state);
            }
            start = end;
        }
        None
    }

    // A slice of a live allocation can reuse a shifted polynomial.
    // Retaining a Weak also prevents an in-place change of ownership
    // from making an old description look current.
    fn read<'a>(
        &self,
        xs: &'a [i64],
        prefix: usize,
        row: usize,
        end: &mut usize,
        terms: &mut Terms<'a>,
    ) -> Option<Form> {
        let (offset, summary) = self.lookup(xs)?;
        let series = match summary {
            Summary::Exact(series) => series,
            Summary::Finite(range) if prefix == 0 => {
                return terms.bind(Term::Column(xs), range.grid?);
            }
            _ => return None,
        };
        let by = offset.checked_sub(prefix)?;
        let piece = series.0.iter().find(|p| row + by < p.end)?;
        *end = (*end).min(piece.end - by);
        piece.value.offset(by)
    }

    fn lookup(&self, xs: &[i64]) -> Option<(usize, &Summary)> {
        for entry in self.0.iter().rev() {
            let Some(owner) = entry.owner.upgrade() else {
                continue;
            };
            let value::Sequence::Packed(data) = &*owner else {
                continue;
            };
            let (Base::Float, full) = data.vector()? else {
                continue;
            };
            let Some(bytes) = xs.as_ptr().addr().checked_sub(full.as_ptr().addr()) else {
                continue;
            };
            let offset = bytes / size_of::<i64>();
            if !full
                .get(offset..)
                .and_then(|rest| rest.get(..xs.len()))
                .is_some_and(|slice| std::ptr::eq(slice, xs))
            {
                continue;
            }
            return Some((offset, &entry.summary));
        }
        None
    }
}

impl Series {
    /// Validate all segments before writing any part of the suffix.
    /// Every index is below MAX_CELLS and converts exactly via i32.
    pub(super) fn fill(&self, out: &mut Vec<i64>) -> Option<()> {
        let mut start = out.len();
        let mut lines = SmallVec::<[(i32, f64, f64); LIMIT]>::new();
        for piece in &self.0 {
            if piece.end <= start {
                continue;
            }
            let (a, b) = piece.value.line(start, piece.end, piece.positive_zero)?;
            lines.push((i32::try_from(piece.end).ok()?, a, b));
            start = piece.end;
        }
        out.try_reserve_exact(start - out.len()).ok()?;
        for (end, a, b) in lines {
            let from = out.len() as i32;
            if b == 0.0 {
                out.resize(end as usize, a.to_bits() as i64);
            } else {
                let words = (from..end).map(move |i| (a + b * f64::from(i)).to_bits() as i64);
                portable::append(words, out);
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests;
