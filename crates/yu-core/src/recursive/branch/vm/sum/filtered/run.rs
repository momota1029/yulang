//! FilteredColumns.pair_eq, word_eq and resume_eq. Resolve all inputs
//! before scanning. A short or unpacked column must still evaluate the
//! original sequence of reads, including any out-of-bounds failure.
use super::*;

type Totals = SmallVec<[(usize, Value); 3]>;

impl Guard {
    fn resolve(&self, cells: &[Slot]) -> Option<Cutoff> {
        let scalar = |i: usize| {
            let atom = cells.get(i)?.atom()?;
            atom.tag.is_none().then_some(&atom.value)
        };
        Some(match self.cutoff {
            Cutoff::Cell(i, base) => match (base, scalar(i)?) {
                (Base::Int, Value::Num(n)) => Cutoff::Int(i64::try_from(n).ok()?),
                (Base::Float, Value::Float(n)) => Cutoff::Float(f64::from_bits(*n)),
                _ => return None,
            },
            x => x,
        })
    }

    pub(in super::super) fn select(
        &self,
        xs: &lists::List,
        n: usize,
        cells: &[Slot],
    ) -> Option<lists::List> {
        let value = match self.resolve(cells)? {
            Cutoff::Int(k) => Value::Num(k.into()),
            Cutoff::Float(k) => Value::Float(k.to_bits()),
            Cutoff::Cell(..) => return None,
        };
        xs.select_rows(n, self.comparison, value)
    }
}

impl Filtered {
    pub(in super::super) fn reduce(
        &self,
        cells: &[Slot],
        end: usize,
        selected: Option<&lists::selection::Selection>,
    ) -> Option<Totals> {
        let scalar = |i: usize| {
            let atom = cells.get(i)?.atom()?;
            atom.tag.is_none().then_some(&atom.value)
        };
        let columns = self
            .columns
            .iter()
            .map(|&i| {
                let Slot::List(xs) = cells.get(i)? else {
                    return None;
                };
                xs.column(match selected {
                    Some(rows) => rows.required.checked_sub(1)?,
                    None => end,
                })
            })
            .collect::<Option<SmallVec<[_; 3]>>>()?;
        let mut sums = self
            .updates
            .iter()
            .map(|u| {
                let seed = scalar(u.state)?;
                Some(match (seed, &u.source) {
                    (Value::Num(n), Source::One) => Acc::Count(Total::new(n)),
                    (Value::Num(n), Source::Int(i)) => {
                        let Column::Int(xs) = columns[*i] else {
                            return None;
                        };
                        Acc::Int(Total::new(n), xs)
                    }
                    (Value::Float(x), Source::Float(i)) => {
                        let Column::Float(xs) = columns[*i] else {
                            return None;
                        };
                        Acc::Real(f64::from_bits(*x), xs)
                    }
                    (Value::Num(n), Source::Words(expr)) => {
                        Acc::Words(Total::new(n), expr.bind(&columns)?)
                    }
                    (Value::Float(x), Source::Reals(expr)) => {
                        Acc::Reals(f64::from_bits(*x), expr.bind(&columns)?)
                    }
                    _ => return None,
                })
            })
            .collect::<Option<SmallVec<[_; 3]>>>()?;
        if let Some(rows) = selected {
            scan(rows.indices(), &mut sums, &columns)?;
        } else if let Some(guard) = self.guard {
            let cutoff = guard.resolve(cells)?;
            match (columns[guard.key], cutoff) {
                (Column::Int(xs), Cutoff::Int(k)) => {
                    guard.comparison.scan(&xs[..end], k, &mut sums, &columns)
                }
                (Column::Float(xs), Cutoff::Float(k)) => {
                    guard.comparison.scan(&xs[..end], k, &mut sums, &columns)
                }
                _ => return None,
            }?;
        } else {
            scan(0..end, &mut sums, &columns)?;
        }
        Some(
            self.updates
                .iter()
                .zip(sums)
                .map(|(u, sum)| (u.state, sum.finish()))
                .collect(),
        )
    }
}

impl Comparison {
    fn scan<T: PartialOrd + Copy>(
        self,
        xs: &[T],
        cutoff: T,
        sums: &mut [Acc<'_>],
        columns: &[Column<'_>],
    ) -> Option<()> {
        let rows = xs
            .iter()
            .enumerate()
            .filter_map(|(i, &x)| self.matches(x, cutoff).then_some(i));
        scan(rows, sums, columns)
    }
}

fn scan(
    rows: impl Iterator<Item = usize>,
    sums: &mut [Acc<'_>],
    columns: &[Column<'_>],
) -> Option<()> {
    let mut wide = Vec::new();
    for i in rows {
        for sum in &mut *sums {
            match sum {
                Acc::Count(n) => n.add(1),
                Acc::Int(n, ys) => n.add(ys[i]),
                Acc::Real(n, ys) => *n = add(*n, ys[i]),
                Acc::Words(n, expr) => {
                    if let Some(x) = expr.eval(i, columns) {
                        n.add(x);
                    } else {
                        *n.widened() += expr.wide(i, columns, &mut wide)?;
                    }
                }
                Acc::Reals(n, expr) => *n = add(*n, expr.eval(i, columns)?),
            }
        }
    }
    Some(())
}

fn add(x: f64, y: f64) -> f64 {
    let z = x + y;
    if z.is_nan() { f64::NAN } else { z }
}

enum Acc<'a> {
    Count(Total),
    Int(Total, &'a [i64]),
    Real(f64, &'a [f64]),
    Words(Total, row::Bound<'a, i64>),
    Reals(f64, row::Bound<'a, f64>),
}

impl Acc<'_> {
    fn finish(self) -> Value {
        match self {
            Self::Count(n) | Self::Int(n, _) | Self::Words(n, _) => Value::Num(n.finish()),
            // Preserve a seed's raw bits when no rows pass (including
            // a NaN supplied by a host). Addition canonicalizes NaNs.
            Self::Real(x, _) | Self::Reals(x, _) => Value::float(x),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unordered_keys_do_not_match_and_reductions_follow_row_order() {
        let keys = [0.0, f64::NAN, -0.0, 0.0, 0.0];
        let nums = [i64::MAX, 12, 1, -1, 0];
        let values = [1.0e20, f64::NAN, 1.0, -1.0e20, 3.0];
        let mut sums = [
            Acc::Count(Total::Word(0)),
            Acc::Int(Total::Word(0), &nums),
            Acc::Real(0.0, &values),
        ];
        Comparison::Equal.scan(&keys, 0.0, &mut sums, &[]).unwrap();
        assert_eq!(
            sums.map(Acc::finish),
            [
                Value::Num(4.into()),
                Value::Num(i64::MAX.into()),
                Value::float(3.0)
            ]
        );
    }

    #[test]
    fn reject_all_preserves_seed_bits_and_invalid_addition_canonicalizes_nan() {
        let mut sums = [
            Acc::Real(-0.0, &[1.0]),
            Acc::Real(f64::INFINITY, &[f64::NEG_INFINITY]),
        ];
        Comparison::Less.scan(&[0], 0, &mut sums, &[]).unwrap();
        let [zero, mut infinity] = sums;
        assert_eq!(zero.finish(), Value::float(-0.0));
        Comparison::Greater
            .scan(&[1], 0, std::slice::from_mut(&mut infinity), &[])
            .unwrap();
        assert_eq!(infinity.finish(), Value::float(f64::NAN));
    }
}
