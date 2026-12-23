//! Facts about fully materialized, immutable columns, local to one VM.
//! An entry identifies the allocation, not a name or a sample of rows.
//! A miss always means executing the ordinary numeric instructions.
use super::*;
mod algebra;
mod evaluate;
use algebra::{Bound, Form};
use std::{collections::VecDeque, rc::Weak};

#[derive(Default)]
pub(super) struct Columns(VecDeque<Entry>);

struct Entry {
    owner: Weak<value::Sequence>,
    pieces: Vec<Piece>,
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
    /// Only exact real maps can produce a fact. The map's actual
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
            let facts = self.evaluate(code, grid, env, prefix, start, &mut end)?;
            facts.validate(end, &ZERO)?;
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

    pub(super) fn record(&mut self, result: &V, Series(pieces): Series) -> Option<()> {
        let V::List(0, owner) = result else {
            return None;
        };
        let (Source::Reals(_), len) = Source::from(result)? else {
            return None;
        };
        if pieces.last()?.end != len {
            return None;
        }
        self.0.retain(|e| e.owner.strong_count() != 0);
        if self.0.len() == LIMIT {
            self.0.pop_front();
        }
        self.0.push_back(Entry {
            owner: Rc::downgrade(owner),
            pieces,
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
        let mut start = 0;
        for _ in 0..LIMIT {
            let mut end = grid.width;
            let facts = self.evaluate(code, grid, env, 0, start, &mut end)?;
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
    fn read(&self, xs: &[i64], prefix: usize, row: usize, end: &mut usize) -> Option<Form> {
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
            let by = offset.checked_sub(prefix)?;
            let piece = entry.pieces.iter().find(|p| row + by < p.end)?;
            *end = (*end).min(piece.end - by);
            return piece.value.offset(by);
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
                out.extend((from..end).map(|i| (a + b * f64::from(i)).to_bits() as i64));
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests;
