//! FilteredColumns.pair_eq, word_eq and resume_eq. Resolve all inputs
//! before scanning. A short or unpacked column must still evaluate the
//! original sequence of reads, including any out-of-bounds failure.
use super::*;

type Totals = SmallVec<[(usize, Value); 3]>;

impl Filtered {
    pub(in super::super) fn prefix(&self, cells: &[Slot], end: usize) -> Option<Totals> {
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
                xs.column(end)
            })
            .collect::<Option<SmallVec<[_; 3]>>>()?;
        let cutoff = match self.cutoff {
            Cutoff::Cell(i, base) => match (base, scalar(i)?) {
                (Base::Int, Value::Num(n)) => Cutoff::Int(i64::try_from(n).ok()?),
                (Base::Float, Value::Float(n)) => Cutoff::Float(f64::from_bits(*n)),
                _ => return None,
            },
            x => x,
        };
        let mut sums = self
            .updates
            .iter()
            .map(|u| {
                let seed = scalar(u.state)?;
                Some(match (seed, u.source) {
                    (Value::Num(n), Source::One) => Acc::Count(Total::new(n)),
                    (Value::Num(n), Source::Int(i)) => {
                        let Column::Int(xs) = columns[i] else {
                            return None;
                        };
                        Acc::Int(Total::new(n), xs)
                    }
                    (Value::Float(x), Source::Float(i)) => {
                        let Column::Float(xs) = columns[i] else {
                            return None;
                        };
                        Acc::Real(f64::from_bits(*x), xs)
                    }
                    _ => return None,
                })
            })
            .collect::<Option<SmallVec<[_; 3]>>>()?;
        match (columns[self.key], cutoff) {
            (Column::Int(xs), Cutoff::Int(k)) => self.comparison.scan(&xs[..end], k, &mut sums),
            (Column::Float(xs), Cutoff::Float(k)) => self.comparison.scan(&xs[..end], k, &mut sums),
            _ => return None,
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
    fn scan<T: PartialOrd + Copy>(self, xs: &[T], cutoff: T, sums: &mut [Acc<'_>]) {
        for (i, &x) in xs.iter().enumerate() {
            let keep = match self {
                Comparison::Less => x < cutoff,
                Comparison::Greater => x > cutoff,
                Comparison::Equal => x == cutoff,
            };
            if keep {
                for sum in &mut *sums {
                    match sum {
                        Acc::Count(n) => n.add(1),
                        Acc::Int(n, ys) => n.add(ys[i]),
                        Acc::Real(n, ys) => {
                            let z = *n + ys[i];
                            *n = if z.is_nan() { f64::NAN } else { z };
                        }
                    }
                }
            }
        }
    }
}

enum Acc<'a> {
    Count(Total),
    Int(Total, &'a [i64]),
    Real(f64, &'a [f64]),
}

impl Acc<'_> {
    fn finish(self) -> Value {
        match self {
            Self::Count(n) | Self::Int(n, _) => Value::Num(n.finish()),
            // Preserve a seed's raw bits when no rows pass (including
            // a NaN supplied by a host). Addition canonicalizes NaNs.
            Self::Real(x, _) => Value::float(x),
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
        Comparison::Equal.scan(&keys, 0.0, &mut sums);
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
        Comparison::Less.scan(&[0], 0, &mut sums);
        let [zero, mut infinity] = sums;
        assert_eq!(zero.finish(), Value::float(-0.0));
        Comparison::Greater.scan(&[1], 0, std::slice::from_mut(&mut infinity));
        assert_eq!(infinity.finish(), Value::float(f64::NAN));
    }
}
