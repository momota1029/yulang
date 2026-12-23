//! Give a non-polynomial input a symbol only when its grid and
//! magnitude are known. The first slots always stand for old fields.
//! A new symbol denotes the current row, never a column average.
use super::*;

pub(super) struct Terms<'a> {
    next: usize,
    values: [Option<Term<'a>>; MAX_FIELDS],
    pub(super) bounds: [Bound; MAX_FIELDS],
}

#[derive(Clone, Copy)]
pub(super) enum Term<'a> {
    Column(&'a [i64]),
    Product(&'a [i64], &'a [i64]),
}

impl<'a> Terms<'a> {
    pub(super) fn new(carried: usize) -> Self {
        // Maps need a polynomial for every output row. A symbol for
        // an arbitrary element is useful only to a reduction.
        Self {
            next: if carried == 0 { MAX_FIELDS } else { carried },
            values: [None; MAX_FIELDS],
            bounds: ZERO,
        }
    }

    pub(super) fn bind(&mut self, term: Term<'a>, bound: Bound) -> Option<Form> {
        let i = self.next;
        *self.values.get_mut(i)? = Some(term);
        self.bounds[i] = bound;
        self.next += 1;
        Some(Form::seed(i))
    }

    pub(super) fn get(&self, f: Form) -> Option<(Term<'a>, Bound)> {
        let i = (0..self.next).find(|&i| f == Form::seed(i))?;
        Some((self.values[i]?, self.bounds[i]))
    }

    pub(super) fn product(&mut self, a: Form, b: Form) -> Option<Form> {
        let (Term::Column(x), left) = self.get(a)? else {
            return None;
        };
        let (Term::Column(y), right) = self.get(b)? else {
            return None;
        };
        self.bind(Term::Product(x, y), left.times(right)?)
    }
}

impl Term<'_> {
    /// RegisterCalls.lane_sum. The bound covers the seed plus *all*
    /// absolute increments in a single exact unit, so also every
    /// partial sum regardless of how the terms are distributed.
    pub(super) fn add_to(self, seed: i64, rows: std::ops::Range<usize>) -> Option<i64> {
        let n = rows.len();
        let real = |x: i64| f64::from_bits(x as u64);
        let sum = match self {
            Self::Column(xs) => {
                let xs = xs.get(rows)?;
                total(n, |i| real(xs[i]))
            }
            Self::Product(xs, ys) => {
                let (xs, ys) = (xs.get(rows.clone())?, ys.get(rows)?);
                total(n, |i| real(xs[i]) * real(ys[i]))
            }
        };
        Some((real(seed) + sum).to_bits() as i64)
    }
}

#[inline]
fn total(len: usize, element: impl Fn(usize) -> f64) -> f64 {
    const LANES: usize = 8;
    let mut lanes = [0.0; LANES];
    let stop = len / LANES * LANES;
    for chunk in (0..stop).step_by(LANES) {
        for (k, lane) in lanes.iter_mut().enumerate() {
            *lane += element(chunk + k);
        }
    }
    for (k, lane) in lanes.iter_mut().take(len - stop).enumerate() {
        *lane += element(stop + k);
    }
    lanes.iter().sum()
}
