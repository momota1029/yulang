//! Choose the operation and operand order once. Only +, -, * and /
//! occur on this edge. All propagate NaN. Keep the running value in a
//! floating-point register and canonicalize every exposed result.
//! Comparisons and selections still read the original operand bits.
use super::*;
use crate::recursive::branch::dense::canonical;

pub(super) enum Real<'a> {
    Total(&'a [i64]),
    Masked {
        values: &'a [i64],
        flags: &'a [i64],
        when: bool,
    },
    Tested {
        values: &'a [i64],
        cmp: Arithmetic,
        limit: i64,
        when: bool,
    },
    Pairs {
        inner: Arithmetic,
        left: &'a [i64],
        right: &'a [i64],
    },
    Updates {
        inner: Arithmetic,
        flip: bool,
        first: &'a [i64],
        last: &'a [i64],
    },
    History {
        old: &'a mut [i64],
        data: &'a mut [i64],
    },
}

impl Real<'_> {
    #[inline]
    pub(super) fn run(self, op: Arithmetic, reverse: bool, seed: i64) -> Option<i64> {
        use Arithmetic::*;
        Some(match (op, reverse) {
            (Add, false) => self.apply(seed, Some(-0.0), |a, b| a + b),
            (Sub, false) => self.apply(seed, Some(0.0), |a, b| a - b),
            (Mul, false) => self.apply(seed, None, |a, b| a * b),
            (Div, false) => self.apply(seed, None, |a, b| a / b),
            (Add, true) => self.apply(seed, Some(-0.0), |a, b| b + a),
            (Sub, true) => self.apply(seed, None, |a, b| b - a),
            (Mul, true) => self.apply(seed, None, |a, b| b * a),
            (Div, true) => self.apply(seed, None, |a, b| b / a),
            _ => return None,
        })
    }

    #[inline]
    fn apply(self, seed: i64, neutral: Option<f64>, op: impl Fn(f64, f64) -> f64) -> i64 {
        let real = |x: i64| f64::from_bits(x as u64);
        let word = |x| canonical(x).to_bits() as i64;
        let mut a = real(seed);
        match self {
            Self::Total([]) => seed,
            Self::Total(xs) => word(xs.iter().fold(a, |s, &x| op(s, real(x)))),
            Self::Masked {
                values,
                flags,
                when,
            } => {
                // MaskedResult.visible: normalize an arithmetic NaN,
                // but preserve an untouched seed, including its payload.
                let mut changed = false;
                for (&value, &flag) in values.iter().zip(flags) {
                    let selected = (flag != 0) == when;
                    let next = op(a, real(value));
                    if selected {
                        a = next;
                    }
                    changed |= selected;
                }
                if changed { word(a) } else { seed }
            }
            Self::Tested {
                values,
                cmp,
                limit,
                when,
            } => {
                // Tested.ordered and changed. Compare and consume the
                // same value in order, preserving an untouched seed.
                let limit = real(limit);
                let fold = |test: fn(f64, f64) -> bool| {
                    // NeutralRows.reduce and untouched. Adding -0.0 or
                    // subtracting +0.0 preserves either sign of zero.
                    // A NaN seed must keep its payload on an empty mask.
                    if let Some(zero) = neutral
                        && !a.is_nan()
                    {
                        let sum = |positive| {
                            values.iter().fold(a, |sum, &x| {
                                let x = real(x);
                                let hit = test(x, limit);
                                let term = if positive {
                                    std::hint::select_unpredictable(hit, x, zero)
                                } else {
                                    std::hint::select_unpredictable(hit, zero, x)
                                };
                                op(sum, term)
                            })
                        };
                        return word(if when { sum(true) } else { sum(false) });
                    }
                    let mut a = a;
                    let mut changed = false;
                    for &x in values {
                        let value = real(x);
                        if test(value, limit) == when {
                            a = op(a, value);
                            changed = true;
                        }
                    }
                    if changed { word(a) } else { seed }
                };
                match cmp {
                    Arithmetic::Eq => fold(|x, y| x == y),
                    Arithmetic::Less => fold(|x, y| x < y),
                    Arithmetic::Greater => fold(|x, y| x > y),
                    _ => unreachable!("comparison"),
                }
            }
            Self::Pairs { inner, left, right } => {
                let pairs = left.iter().zip(right).map(|(&x, &y)| (real(x), real(y)));
                use Arithmetic::*;
                word(match inner {
                    Add => pairs.fold(a, |s, (x, y)| op(s, x + y)),
                    Sub => pairs.fold(a, |s, (x, y)| op(s, x - y)),
                    Mul => pairs.fold(a, |s, (x, y)| op(s, x * y)),
                    Div => pairs.fold(a, |s, (x, y)| op(s, x / y)),
                    _ => unreachable!("a comparison returns a bit"),
                })
            }
            Self::Updates {
                inner,
                flip,
                first,
                last,
            } => {
                // OrderedRows.pair and exposed. Round the first
                // operation before using its result in the second.
                let pairs = first.iter().zip(last).map(|(&x, &y)| (real(x), real(y)));
                use Arithmetic::*;
                word(match (inner, flip) {
                    (Add, false) => pairs.fold(a, |s, (x, y)| op(s + x, y)),
                    (Sub, false) => pairs.fold(a, |s, (x, y)| op(s - x, y)),
                    (Mul, false) => pairs.fold(a, |s, (x, y)| op(s * x, y)),
                    (Div, false) => pairs.fold(a, |s, (x, y)| op(s / x, y)),
                    (Add, true) => pairs.fold(a, |s, (x, y)| op(x + s, y)),
                    (Sub, true) => pairs.fold(a, |s, (x, y)| op(x - s, y)),
                    (Mul, true) => pairs.fold(a, |s, (x, y)| op(x * s, y)),
                    (Div, true) => pairs.fold(a, |s, (x, y)| op(x / s, y)),
                    _ => unreachable!("a comparison returns a bit"),
                })
            }
            Self::History { old, data } => {
                let mut bits = seed;
                for (previous, x) in old.iter_mut().zip(data) {
                    *previous = bits;
                    a = op(a, real(*x));
                    bits = word(a);
                    *x = bits;
                }
                bits
            }
        }
    }
}
