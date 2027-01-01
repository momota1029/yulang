//! The two hidden coordinates contain zero and the current range item.
//! Missing edges stand for the additive identity in either direction.
//! See Tropical.compose and Tropical.fold.
use super::series::{self, Action};

pub(super) const DIM: usize = series::WIDTH + 2;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Extreme {
    Min,
    Max,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Row([Option<i64>; DIM]);

struct Transition {
    direction: Extreme,
    rows: [Row; DIM],
    width: usize,
}

impl Action for Transition {
    type State = [i128; DIM];

    fn apply(&mut self, values: &mut Self::State) -> Option<()> {
        let old = *values;
        for (dst, row) in values[..self.width].iter_mut().zip(&self.rows) {
            let mut best = None;
            for (j, w) in row.edges(self.width) {
                self.direction
                    .include(&mut best, old[j].checked_add(i128::from(w))?);
            }
            *dst = best?;
        }
        Some(())
    }

    fn square(&mut self) -> Option<()> {
        let mut square = [Row::EMPTY; DIM];
        for (dst, row) in square[..self.width].iter_mut().zip(&self.rows) {
            for (j, w) in row.edges(self.width) {
                for (k, v) in self.rows[j].edges(self.width) {
                    self.direction.include(&mut dst.0[k], w.checked_add(v)?);
                }
            }
        }
        self.rows = square;
        Some(())
    }
}

impl Extreme {
    /// A vector contains only finite values. A row without a reachable
    /// input, or a failed checked operation, declines the whole fold.
    pub(super) fn run(
        self,
        rows: [Row; DIM],
        width: usize,
        mut values: [i128; DIM],
        n: usize,
    ) -> Option<[i128; DIM]> {
        Transition {
            direction: self,
            rows,
            width,
        }
        .repeat(&mut values, n)?;
        Some(values)
    }

    fn include<T: Ord + Copy>(self, place: &mut Option<T>, x: T) {
        *place = Some(match (*place, self) {
            (None, _) => x,
            (Some(y), Self::Min) => x.min(y),
            (Some(y), Self::Max) => x.max(y),
        });
    }

    pub(super) fn select(self, mut a: Row, b: Row) -> Row {
        for (j, w) in b.edges(DIM) {
            self.include(&mut a.0[j], w);
        }
        a
    }
}

impl Row {
    pub(super) const EMPTY: Self = Self([None; DIM]);

    pub(super) fn term(col: usize, weight: i64) -> Self {
        let mut row = Self::EMPTY;
        row.0[col] = Some(weight);
        row
    }

    fn edges(&self, width: usize) -> impl Iterator<Item = (usize, i64)> {
        self.0[..width]
            .iter()
            .enumerate()
            .filter_map(|(i, &w)| Some((i, w?)))
    }

    pub(super) fn constant(&self) -> Option<i64> {
        let w = self.0[0]?;
        self.0[1..].iter().all(Option::is_none).then_some(w)
    }

    pub(super) fn shift(mut self, delta: i64) -> Option<Self> {
        for w in self.0.iter_mut().flatten() {
            *w = w.checked_add(delta)?;
        }
        Some(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sparse_negative_cycles_and_ties_use_the_same_predecessor_values() {
        for f in [Extreme::Min, Extreme::Max] {
            for width in 2..=DIM {
                let mut rows = [Row::EMPTY; DIM];
                let mut seed = [0; DIM];
                for j in 0..width {
                    seed[j] = (j as i128 - 2) * 23;
                    rows[j] = f.select(
                        Row::term((j + 1) % width, j as i64 - 4),
                        Row::term((j * 3) % width, 5 - j as i64),
                    );
                }
                let mut expected = seed;
                for n in 0..=72 {
                    assert_eq!(f.run(rows, width, seed, n).unwrap(), expected);
                    let old = expected;
                    for j in 0..width {
                        let a = old[(j + 1) % width] + j as i128 - 4;
                        let b = old[(j * 3) % width] + 5 - j as i128;
                        expected[j] = if f == Extreme::Min {
                            a.min(b)
                        } else {
                            a.max(b)
                        };
                    }
                }
            }
        }
    }

    #[test]
    fn no_finite_sentinel_or_wrapped_weight() {
        for f in [Extreme::Min, Extreme::Max] {
            for w in [i64::MIN, i64::MAX] {
                let mut rows = [Row::EMPTY; DIM];
                assert!(f.run(rows, 1, [0; DIM], 1).is_none());
                rows[0] = Row::term(0, w);
                assert_eq!(f.run(rows, 1, [0; DIM], 1).unwrap()[0], i128::from(w));
                assert!(f.run(rows, 1, [0; DIM], 2).is_none());
            }
        }
    }
}
