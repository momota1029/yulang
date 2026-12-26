//! A comparison of affine integer expressions selects one interval
//! per row. Check the complete map before emitting any part of it
//! (RegisterCalls.map_checked), including operations in the other arm.
use super::*;
use std::ops::Range;

pub(in super::super) fn fill_grid(
    code: &Kernel,
    grid: &Grid,
    env: &[i64; real::SLOTS],
    out: &mut Vec<i64>,
) -> Option<()> {
    let (Axis::Range(row), Axis::Range(col)) = (&grid.rows, &grid.cols) else {
        return None;
    };
    // Keep narrow rows on the block scheduler, where many of them
    // share a single dispatch instead of paying for a split each.
    if grid.width < 16
        || code.fold
        || !out.is_empty()
        || !grid.columns.is_empty()
        || code.result() != Kind::Real
    {
        return None;
    }
    let size = grid.height.checked_mul(grid.width)?;
    if !(1..=MAX_CELLS).contains(&size) {
        return None;
    }
    let (last, body) = code.nodes.split_last()?;
    let Expr::Choose(test, yes, no) = last.op else {
        return None;
    };
    if code.outputs.as_slice() != [body.len() as Slot] {
        return None;
    }
    let mut terms = SmallVec::<[Term; 16]>::new();
    for node in body {
        let get = |i: Slot| terms[i as usize];
        let term = match node.op {
            Expr::Row => Term::Int(Affine((*row).try_into().ok()?, 1, 0)),
            Expr::Item => Term::Int(Affine((*col).try_into().ok()?, 0, 1)),
            Expr::Fixed(x) => Term::constant(node.kind, x)?,
            Expr::Capture(i) => Term::constant(node.kind, env[i as usize])?,
            Expr::Binary(op, x, y) => get(x).binary(op, get(y))?,
            Expr::Float(i) => {
                let Term::Int(line) = get(i) else { return None };
                Term::Real(Output::Line(line, None))
            }
            _ => return None,
        };
        if let Term::Int(line) | Term::Test(_, line) = term
            && !line.fits(grid)
        {
            return None;
        }
        terms.push(term);
    }
    let Term::Test(op, diff) = terms[test as usize] else {
        return None;
    };
    let (Term::Real(yes), Term::Real(no)) = (terms[yes as usize], terms[no as usize]) else {
        return None;
    };
    out.try_reserve_exact(size).ok()?;
    let width = grid.width as i32;
    for i in 0..grid.height as i32 {
        let inside = diff.interval(op, i, width);
        no.write(out, i, 0..inside.start);
        yes.write(out, i, inside.clone());
        no.write(out, i, inside.end..width);
    }
    Some(())
}

#[derive(Clone, Copy)]
enum Term {
    Int(Affine),
    Test(Arithmetic, Affine),
    Real(Output),
}

impl Term {
    fn constant(kind: Kind, x: i64) -> Option<Self> {
        match kind {
            Kind::Int => Some(Self::Int(Affine(x.try_into().ok()?, 0, 0))),
            Kind::Real => Some(Self::Real(Output::Bits(x))),
            Kind::Bit => None,
        }
    }

    fn binary(self, op: Arithmetic, rhs: Self) -> Option<Self> {
        use Arithmetic::*;
        use Output::*;
        use Term::*;
        Some(match (self, op, rhs) {
            (Int(a), Add | Sub, Int(b)) => Int(a.combine(op, b)?),
            (Int(a), Less | Greater | Eq, Int(b)) => Test(op, a.combine(Sub, b)?),
            (Int(Affine(k, 0, 0)), Mul, Int(Affine(a, b, c)))
            | (Int(Affine(a, b, c)), Mul, Int(Affine(k, 0, 0))) => Int(Affine(
                a.checked_mul(k)?,
                b.checked_mul(k)?,
                c.checked_mul(k)?,
            )),
            (Real(Line(line, None)), Mul, Real(Bits(x)))
            | (Real(Bits(x)), Mul, Real(Line(line, None))) => {
                let scale = f64::from_bits(x as u64);
                if !scale.is_finite() {
                    return None;
                }
                Real(Line(line, Some(scale)))
            }
            _ => return None,
        })
    }
}

// a + b*i + c*j, with indices relative to the two range origins.
#[derive(Clone, Copy)]
struct Affine(i32, i32, i32);

impl Affine {
    fn combine(self, op: Arithmetic, rhs: Self) -> Option<Self> {
        let f = if op == Arithmetic::Add {
            i32::checked_add
        } else {
            i32::checked_sub
        };
        Some(Self(
            f(self.0, rhs.0)?,
            f(self.1, rhs.1)?,
            f(self.2, rhs.2)?,
        ))
    }

    // Bound every partial sum, including the newly factored products.
    // MAX_CELLS bounds both dimensions, so this bound fits in i64.
    fn fits(self, grid: &Grid) -> bool {
        i64::from(self.0).abs()
            + i64::from(self.1).abs() * (grid.height - 1) as i64
            + i64::from(self.2).abs() * (grid.width - 1) as i64
            <= i64::from(i32::MAX)
    }

    fn interval(self, op: Arithmetic, row: i32, width: i32) -> Range<i32> {
        let mut a = i64::from(self.0 + self.1 * row);
        let mut b = i64::from(self.2);
        if op == Arithmetic::Greater {
            (a, b) = (-a, -b);
        }
        if b == 0 {
            let yes = if op == Arithmetic::Eq { a == 0 } else { a < 0 };
            return 0..if yes { width } else { 0 };
        }
        if op == Arithmetic::Eq {
            let j = -a / b;
            return if -a % b == 0 && (0..i64::from(width)).contains(&j) {
                j as i32..j as i32 + 1
            } else {
                0..0
            };
        }
        // Solve a + b*j < 0, rounding the boundary towards minus infinity.
        let clamp = |n: i64| n.clamp(0, i64::from(width)) as i32;
        if b > 0 {
            0..clamp((-a - 1).div_euclid(b) + 1)
        } else {
            clamp(a.div_euclid(-b) + 1)..width
        }
    }
}

#[derive(Clone, Copy)]
enum Output {
    Bits(i64),
    Line(Affine, Option<f64>),
}

impl Output {
    fn write(self, out: &mut Vec<i64>, row: i32, cols: Range<i32>) {
        if cols.is_empty() {
            return;
        }
        match self {
            Self::Bits(x) => out.resize(out.len() + cols.len(), x),
            Self::Line(Affine(a, b, c), scale) => {
                let start = a + b * row;
                let factor = scale.unwrap_or(1.0);
                // Conversion is exact. Keep the single original rounding
                // and zero sign. A finite factor cannot produce a NaN here.
                append(
                    cols.map(move |j| (f64::from(start + c * j) * factor).to_bits() as i64),
                    out,
                );
            }
        }
    }
}

#[cfg(test)]
mod tests;
