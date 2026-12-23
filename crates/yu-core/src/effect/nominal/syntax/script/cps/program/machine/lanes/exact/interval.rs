//! Prove a silent guard for a whole column even if the individual
//! values required rounding. Bounds use the same rounded operations
//! as the kernel. Neither an infinity nor a NaN can be an endpoint.
//! Separately track a common binary unit only while every value
//! is an exact multiple with a known bound on its coefficient.
use super::*;
mod invariant;

#[derive(Clone, Copy)]
pub(super) struct Range {
    span: Span,
    pub(super) grid: Option<Bound>,
}

#[derive(Clone, Copy)]
struct Span(f64, f64);

impl Columns {
    // A column may stay on one side of zero and touch it. Retain
    // that fact even when there is no positive magnitude bound.
    pub(in super::super) fn one_sided(
        &self,
        xs: &[i64],
        rhs: Option<(Arithmetic, &[i64])>,
    ) -> Option<f64> {
        let first = self.range(xs)?;
        let Span(lo, hi) = match rhs {
            Some((op, ys)) => first
                .binary(op, self.range(ys)?, std::ptr::eq(xs, ys))?
                .number()?,
            None => first.span,
        };
        (lo >= 0.0 || hi <= 0.0).then(|| lo.max(-hi))
    }

    pub(super) fn enclose(
        &self,
        code: &Kernel,
        grid: &Grid,
        env: &[i64; real::SLOTS],
        prefix: &[i64],
    ) -> Option<Range> {
        let mut range = self.step(code, grid, env, None, 0..grid.width)?.range()?;
        for &bits in prefix {
            range = range.join(Range::real(bits)?);
        }
        Some(range)
    }

    fn step(
        &self,
        code: &Kernel,
        grid: &Grid,
        env: &[i64; real::SLOTS],
        seed: Option<ValueRange>,
        rows: std::ops::Range<usize>,
    ) -> Option<ValueRange> {
        use Expr::*;
        if rows.is_empty() || rows.end > grid.width {
            return None;
        }
        let read = |xs: &[i64]| self.range(xs.get(rows.clone())?);
        let mut slots = SmallVec::<[ValueRange; 16]>::new();
        for n in &code.nodes {
            let get = |k: Slot| slots[k as usize];
            let result = match n.op {
                Seed(0) => seed?,
                Item => ValueRange::Number(match &grid.cols {
                    Axis::Range(first) => {
                        let at = |i| integer(first.checked_add(i64::try_from(i).ok()?)?);
                        Range::integers(Span(at(rows.start)?, at(rows.end - 1)?))
                    }
                    Axis::Values(xs) if n.kind == Kind::Real => read(xs)?,
                    _ => return None,
                }),
                Column(k) if n.kind == Kind::Real => {
                    ValueRange::Number(read(grid.columns.get(k as usize)?)?)
                }
                Capture(k) => ValueRange::literal(n.kind, env[k as usize])?,
                Fixed(x) => ValueRange::literal(n.kind, x)?,
                Float(x) => get(x),
                DivideInt(op, x, y) => {
                    let span = get(x).number()?.division(op, get(y).number()?)?;
                    ValueRange::Number(Range::integers(span))
                }
                Binary(op, x, y) if n.kind == Kind::Int => {
                    let span = get(x).number()?.integers(op, get(y).number()?)?;
                    ValueRange::Number(Range::integers(span))
                }
                Binary(op, x, y) => get(x).range()?.binary(op, get(y).range()?, x == y)?,
                Not(x) => ValueRange::Truth(get(x).truth()?.map(|b| !b)),
                Choose(c, x, y) => match get(c).truth()? {
                    Some(true) => get(x),
                    Some(false) => get(y),
                    None => {
                        let mut either = get(x).join(get(y))?;
                        if seed.is_some() {
                            either.refine(code.nodes[c as usize].op, (x, y), get(x), get(y));
                        }
                        either
                    }
                },
                Check(c, expect) if get(c).truth()? == Some(expect) => {
                    ValueRange::Truth(Some(false))
                }
                _ => return None,
            };
            slots.push(result);
        }
        Some(slots[code.outputs[0] as usize])
    }

    fn range(&self, xs: &[i64]) -> Option<Range> {
        if let &[only] = xs {
            return Range::real(only);
        }
        let (offset, summary) = self.lookup(xs)?;
        match summary {
            Summary::Finite(span) => Some(*span),
            Summary::Exact(series) => {
                // Polynomials use the owner's row numbers even when
                // evaluating a proper subrange of a borrowed slice.
                let mut start = offset;
                let stop = start.checked_add(xs.len())?;
                let mut range: Option<Range> = None;
                for piece in &series.0 {
                    if piece.end <= start {
                        continue;
                    }
                    let end = piece.end.min(stop);
                    let part = Range {
                        span: piece.value.span(start, end)?,
                        grid: piece.value.bound(end, &ZERO),
                    };
                    range = Some(range.map_or(part, |s| s.join(part)));
                    if end == stop {
                        return range;
                    }
                    start = end;
                }
                None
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

impl Range {
    fn real(bits: i64) -> Option<Self> {
        Some(Self {
            span: Span::real(bits)?,
            grid: Form::real(bits)?.bound(1, &ZERO),
        })
    }

    fn integers(span: Span) -> Self {
        Self {
            span,
            grid: Bound::integer(span.0.abs().max(span.1.abs()) as i64),
        }
    }

    fn join(self, b: Self) -> Self {
        Self {
            span: self.span.join(b.span),
            grid: self.grid.zip(b.grid).and_then(|(x, y)| x.cover(y)),
        }
    }

    fn binary(self, op: Arithmetic, b: Self, same: bool) -> Option<ValueRange> {
        use Arithmetic::*;
        use ValueRange::*;
        let Span(lo, hi) = self.span;
        let Span(first, last) = b.span;
        // Only the same *operand* establishes a correlation. Equal
        // intervals can represent completely different sequences.
        match op {
            Sub if same => return Some(Number(Self::integers(Span(0.0, 0.0)))),
            Eq if same => return Some(Truth(Some(true))),
            Eq if lo == hi && first == last => return Some(Truth(Some(lo == first))),
            Eq => return Some(Truth((hi < first || lo > last).then_some(false))),
            Greater => return b.binary(Less, self, same),
            Less if same || lo >= last => return Some(Truth(Some(false))),
            Less => return Some(Truth((hi < first).then_some(true))),
            Div if first <= 0.0 && last >= 0.0 => return None,
            _ => (),
        }
        let span = self.span.corners(b.span, |a, b| {
            Some(match op {
                Add => a + b,
                Sub => a - b,
                Mul => a * b,
                Div => a / b,
                _ => return None,
            })
        })?;
        let grid = self.grid.zip(b.grid).and_then(|(x, y)| match op {
            Add | Sub => x.plus(y),
            Mul => x.times(y),
            _ => None,
        });
        Some(Number(Self { span, grid }))
    }
}

#[derive(Clone, Copy)]
enum ValueRange {
    Number(Range),
    Truth(Option<bool>),
}

impl ValueRange {
    fn literal(kind: Kind, bits: i64) -> Option<Self> {
        Some(match kind {
            Kind::Bit => Self::Truth(Some(bits != 0)),
            Kind::Real => Self::Number(Range::real(bits)?),
            Kind::Int => {
                let n = integer(bits)?;
                Self::Number(Range::integers(Span(n, n)))
            }
        })
    }

    fn number(self) -> Option<Span> {
        Some(self.range()?.span)
    }

    fn range(self) -> Option<Range> {
        match self {
            Self::Number(range) => Some(range),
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
mod tests;
