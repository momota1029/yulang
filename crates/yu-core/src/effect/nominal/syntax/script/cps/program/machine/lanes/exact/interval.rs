//! Prove a silent guard for a whole column even if the individual
//! values required rounding. Bounds use the same rounded operations
//! as the kernel. Neither an infinity nor a NaN can be an endpoint.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct Span(f64, f64);

impl Columns {
    pub(super) fn enclose(
        &self,
        code: &Kernel,
        grid: &Grid,
        env: &[i64; real::SLOTS],
        prefix: &[i64],
    ) -> Option<Span> {
        use Expr::*;
        let mut slots = SmallVec::<[ValueRange; 16]>::new();
        for n in &code.nodes {
            let get = |k: Slot| slots[k as usize];
            let result = match n.op {
                // The sole caller for folds has proved that the output
                // is the unchanged dummy seed of a guard.
                Seed(0) => ValueRange::Number(Span(0.0, 0.0)),
                Item => ValueRange::Number(match &grid.cols {
                    Axis::Range(first) => {
                        let end =
                            first.checked_add(i64::try_from(grid.width.checked_sub(1)?).ok()?)?;
                        Span(integer(*first)?, integer(end)?)
                    }
                    Axis::Values(xs) if n.kind == Kind::Real => self.range(xs)?,
                    _ => return None,
                }),
                Column(k) if n.kind == Kind::Real => {
                    ValueRange::Number(self.range(grid.columns.get(k as usize)?)?)
                }
                Capture(k) => ValueRange::literal(n.kind, env[k as usize])?,
                Fixed(x) => ValueRange::literal(n.kind, x)?,
                Float(x) => get(x),
                DivideInt(op, x, y) => {
                    ValueRange::Number(get(x).number()?.division(op, get(y).number()?)?)
                }
                Binary(op, x, y) if n.kind == Kind::Int => {
                    ValueRange::Number(get(x).number()?.integers(op, get(y).number()?)?)
                }
                Binary(op, x, y) => get(x).number()?.binary(op, get(y).number()?, x == y)?,
                Not(x) => ValueRange::Truth(get(x).truth()?.map(|b| !b)),
                Choose(c, x, y) => match get(c).truth()? {
                    Some(true) => get(x),
                    Some(false) => get(y),
                    None => get(x).join(get(y))?,
                },
                Check(c, expect) if get(c).truth()? == Some(expect) => {
                    ValueRange::Truth(Some(false))
                }
                _ => return None,
            };
            slots.push(result);
        }
        let mut span = slots[code.outputs[0] as usize].number()?;
        for &bits in prefix {
            span = span.join(Span::real(bits)?);
        }
        Some(span)
    }

    fn range(&self, xs: &[i64]) -> Option<Span> {
        match self.lookup(xs)?.1 {
            Summary::Finite(span) => Some(*span),
            Summary::Exact(series) => {
                // A bound for the owner also bounds every borrowed
                // slice. It need not be tight for a proper subrange.
                let mut start = 0;
                let mut range: Option<Span> = None;
                for piece in &series.0 {
                    let span = piece.value.span(start, piece.end)?;
                    range = Some(range.map_or(span, |s| s.join(span)));
                    start = piece.end;
                }
                range
            }
        }
    }
}

fn integer(x: i64) -> Option<f64> {
    (x.unsigned_abs() <= 1 << 53).then_some(x as f64)
}

impl Form {
    fn span(self, start: usize, end: usize) -> Option<Span> {
        if let Some((a, b)) = self.line(start, end, true) {
            let x = a + (start as f64) * b;
            let y = a + ((end - 1) as f64) * b;
            return Some(Span(x.min(y), x.max(y)));
        }
        let max = self.bound(end, &ZERO)?.magnitude()?;
        Some(Span(-max, max))
    }
}

impl Span {
    fn real(bits: i64) -> Option<Self> {
        let x = f64::from_bits(bits as u64);
        x.is_finite().then_some(Self(x, x))
    }

    fn join(self, b: Self) -> Self {
        Self(self.0.min(b.0), self.1.max(b.1))
    }

    // Integer endpoints stay within the exact conversion interval.
    // Perform these operations in i64 first: a rounded double at
    // the boundary could otherwise hide a step beyond 2^53.
    fn integers(self, op: Arithmetic, b: Self) -> Option<Self> {
        self.corners(b, |x, y| {
            let (x, y) = (x as i64, y as i64);
            integer(match op {
                Arithmetic::Add => x.checked_add(y)?,
                Arithmetic::Sub => x.checked_sub(y)?,
                Arithmetic::Mul => x.checked_mul(y)?,
                _ => return None,
            })
        })
    }

    fn division(self, op: real::IntegerDivision, b: Self) -> Option<Self> {
        if b.0 <= 0.0 && b.1 >= 0.0 {
            return None;
        }
        match op {
            real::IntegerDivision::Quotient => {
                self.corners(b, |x, y| integer(op.checked(x as i64, y as i64)?))
            }
            real::IntegerDivision::Remainder => {
                // Interior remainders can exceed both endpoint
                // remainders. Only use the dividend's sign and the
                // bound on the magnitude of the divisor.
                let max = b.0.abs().max(b.1.abs()) - 1.0;
                Some(Self(self.0.min(0.0).max(-max), self.1.max(0.0).min(max)))
            }
        }
    }

    fn binary(self, op: Arithmetic, b: Self, same: bool) -> Option<ValueRange> {
        use Arithmetic::*;
        use ValueRange::*;
        let Self(lo, hi) = self;
        // Only the same *operand* establishes a correlation. Equal
        // intervals can represent completely different sequences.
        match op {
            Sub if same => return Some(Number(Self(0.0, 0.0))),
            Eq if same => return Some(Truth(Some(true))),
            Eq if lo == hi && b.0 == b.1 => return Some(Truth(Some(lo == b.0))),
            Eq => return Some(Truth((hi < b.0 || lo > b.1).then_some(false))),
            Greater => return b.binary(Less, self, same),
            Less if same || lo >= b.1 => return Some(Truth(Some(false))),
            Less => return Some(Truth((hi < b.0).then_some(true))),
            Div if b.0 <= 0.0 && b.1 >= 0.0 => return None,
            _ => (),
        }
        self.corners(b, |a, b| {
            Some(match op {
                Add => a + b,
                Sub => a - b,
                Mul => a * b,
                Div => a / b,
                _ => return None,
            })
        })
        .map(Number)
    }

    // Only for operations attaining both extrema at corners of
    // this rectangle. Rounding and truncation are monotone.
    fn corners(self, b: Self, apply: impl Fn(f64, f64) -> Option<f64>) -> Option<Self> {
        let Self(lo, hi) = self;
        let mut span = Self(f64::INFINITY, f64::NEG_INFINITY);
        for (a, b) in [(lo, b.0), (lo, b.1), (hi, b.0), (hi, b.1)] {
            let x = apply(a, b)?;
            if !x.is_finite() {
                return None;
            }
            span = span.join(Self(x, x));
        }
        Some(span)
    }
}

#[derive(Clone, Copy)]
enum ValueRange {
    Number(Span),
    Truth(Option<bool>),
}

impl ValueRange {
    fn literal(kind: Kind, bits: i64) -> Option<Self> {
        Some(match kind {
            Kind::Bit => Self::Truth(Some(bits != 0)),
            Kind::Real => Self::Number(Span::real(bits)?),
            Kind::Int => {
                let n = integer(bits)?;
                Self::Number(Span(n, n))
            }
        })
    }

    fn number(self) -> Option<Span> {
        match self {
            Self::Number(span) => Some(span),
            _ => None,
        }
    }

    fn truth(self) -> Option<Option<bool>> {
        match self {
            Self::Truth(x) => Some(x),
            _ => None,
        }
    }

    fn join(self, b: Self) -> Option<Self> {
        match (self, b) {
            (Self::Number(x), Self::Number(y)) => Some(Self::Number(x.join(y))),
            (Self::Truth(x), Self::Truth(y)) => Some(Self::Truth(if x == y { x } else { None })),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Arithmetic::*;

    #[test]
    fn bounds_include_rounded_values_on_both_sides_of_zero() {
        for (a, b) in [
            ([-3.0, -0.0, 1.3, 14.0], [0.2, 0.8, 3.5]),
            ([-2.0, 0.1, 0.7, 1.0], [-7.5, -0.5, -0.3]),
            (
                [0.0, f64::from_bits(1), f64::MIN_POSITIVE, 1.0],
                [2.0, 5.0, 11.0],
            ),
        ] {
            for op in [Add, Sub, Mul, Div] {
                let Span(low, high) = Span(a[0], a[3])
                    .binary(op, Span(b[0], b[2]), false)
                    .unwrap()
                    .number()
                    .unwrap();
                for x in a {
                    for y in b {
                        let v = match op {
                            Add => x + y,
                            Sub => x - y,
                            Mul => x * y,
                            Div => x / y,
                            _ => unreachable!(),
                        };
                        assert!(low <= v && v <= high);
                    }
                }
            }
        }
    }

    #[test]
    fn matching_intervals_do_not_establish_equality() {
        let x = Span(-1.0, 2.0);
        let Span(lo, hi) = x.binary(Sub, x, false).unwrap().number().unwrap();
        assert_eq!((lo, hi), (-3.0, 3.0));
        assert_eq!(x.binary(Eq, x, false).unwrap().truth(), Some(None));
        assert_eq!(x.binary(Eq, x, true).unwrap().truth(), Some(Some(true)));
        let Span(lo, hi) = x.binary(Sub, x, true).unwrap().number().unwrap();
        assert_eq!((lo, hi), (0.0, 0.0));
    }

    #[test]
    fn integer_intervals_keep_interior_remainders_and_exact_endpoints() {
        use real::IntegerDivision::{Quotient, Remainder};
        for (x, y) in [(-20, 20), (0, 20), (-34, -8), (15, 64)] {
            let a = Span(x as f64, y as f64);
            for (lo, hi) in [(-11, -5), (1, 16), (7, 7)] {
                let b = Span(lo as f64, hi as f64);
                for op in [Quotient, Remainder] {
                    let span = a.division(op, b).unwrap();
                    for n in x..=y {
                        for d in lo..=hi {
                            let v = op.checked(n, d).unwrap() as f64;
                            assert!(span.0 <= v && v <= span.1);
                        }
                    }
                }
            }
        }
        let a = Span(0.0, (1i64 << 53) as f64);
        assert!(a.integers(Add, Span(1.0, 1.0)).is_none());
        assert!(a.integers(Mul, a).is_none());
        assert!(a.division(Remainder, Span(-2.0, 1.0)).is_none());
    }

    #[test]
    fn nonfinite_or_unbounded_inputs_decline_the_check() {
        let x = Span(-1.0, 2.0);
        for d in [x, Span(-1.0, -0.0), Span(0.0, 1.0), Span(-0.0, 0.0)] {
            assert!(x.binary(Div, d, false).is_none());
        }
        assert!(x.binary(Mul, Span(0.0, f64::MAX), false).is_none());
        for v in [f64::NAN, f64::NEG_INFINITY, f64::INFINITY] {
            assert!(Span::real(v.to_bits() as i64).is_none());
        }
        assert!(integer((1 << 53) + 1).is_none());
    }
}
