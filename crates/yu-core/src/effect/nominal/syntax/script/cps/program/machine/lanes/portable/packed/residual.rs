//! Ordered additions, optionally with a second field accumulating
//! the rounding error. Only the arithmetic data flow matters,
//! including the choice on a tie.
use super::*;
use crate::recursive::branch::dense::canonical;
use Arithmetic::{Add, Greater, Less, Mul, Sub};

mod interval;

pub(super) fn plain(
    code: &Kernel,
    grid: &Grid,
    mut state: State,
    columns: &exact::Columns,
) -> Option<(State, Route)> {
    if grid.width < interval::ROWS {
        return None;
    }
    let (Add, false, scans::Input::Direct(x)) = code.update(0, code.outputs[0])? else {
        return None;
    };
    let input = term(code, grid, x)?;
    total(code)?;
    let (Sum(s, _), rounded) = add::<false>(Sum(real(state[0]), 0.0), input, columns)?;
    state[0] = canonical(s).to_bits() as i64;
    Some((state, Route::Streamed(rounded)))
}

pub(super) fn run(
    code: &Kernel,
    grid: &Grid,
    mut state: State,
    low: usize,
    columns: &exact::Columns,
) -> Option<(State, Route)> {
    if code.carried() != 2 {
        return None;
    }
    let high = 1 - low;
    let next = code.outputs[high];
    let (Add, false, scans::Input::Direct(item)) = code.update(high as Slot, next)? else {
        return None;
    };
    let (Add, false, correction) = code.update(low as Slot, code.outputs[low])? else {
        return None;
    };
    verify(code, high as Slot, item, next, correction)?;

    let initial = Sum(real(state[high]), real(state[low]));
    let (Sum(s, c), rounded) = add::<true>(initial, term(code, grid, item)?, columns)?;
    // The grid is nonempty. Both outputs pass through arithmetic on
    // every row, so no original NaN payload escapes via a selection.
    state[high] = canonical(s).to_bits() as i64;
    state[low] = canonical(c).to_bits() as i64;
    Some((state, Route::Streamed(rounded)))
}

fn add<const COMPENSATE: bool>(
    initial: Sum,
    input: ordered::Real<'_>,
    columns: &exact::Columns,
) -> Option<(Sum, usize)> {
    Some(match input {
        ordered::Real::Total(xs) => {
            let floor = columns.one_sided(xs, None);
            interval::run::<COMPENSATE>(initial, xs, xs, floor, |x, _| x)
        }
        ordered::Real::Pairs { inner, left, right } => {
            let floor = columns.one_sided(left, Some((inner, right)));
            match inner {
                Add => interval::run::<COMPENSATE>(initial, left, right, floor, |x, y| x + y),
                Sub => interval::run::<COMPENSATE>(initial, left, right, floor, |x, y| x - y),
                Mul => interval::run::<COMPENSATE>(initial, left, right, floor, |x, y| x * y),
                Arithmetic::Div => {
                    interval::run::<COMPENSATE>(initial, left, right, floor, |x, y| x / y)
                }
                _ => return None,
            }
        }
        ordered::Real::Masked { .. }
        | ordered::Real::Tested { .. }
        | ordered::Real::History { .. }
        | ordered::Real::Updates { .. } => return None,
    })
}

fn verify(code: &Kernel, old: Slot, x: Slot, next: Slot, correction: scans::Input) -> Option<()> {
    let expr = |i: Slot| code.nodes[i as usize].op;
    let (test, yes, no) = match correction {
        scans::Input::Select(test, yes, no) => (test, yes, no),
        scans::Input::Direct(v) => {
            let Expr::Choose(t, a, b) = expr(v) else {
                return None;
            };
            (t, a, b)
        }
    };
    let (a, b) = match expr(test) {
        Expr::Binary(Greater, a, b) | Expr::Binary(Less, b, a) => (a, b),
        _ => return None,
    };
    let error = |id, first, last| {
        matches!(expr(id), Expr::Binary(Add, d, y)
            if y == last && expr(d) == Expr::Binary(Sub, first, next))
    };
    (error(yes, old, x) && error(no, x, old) && magnitude(code, a, old) && magnitude(code, b, x))
        .then_some(())
}

// This equivalence is for comparisons only. In particular the source
// expression can return the original negative zero or a signed NaN.
fn magnitude(code: &Kernel, value: Slot, x: Slot) -> bool {
    let expr = |i: Slot| code.nodes[i as usize].op;
    let Expr::Choose(test, neg, same) = expr(value) else {
        return false;
    };
    let zero = match expr(test) {
        Expr::Binary(Less, a, b) | Expr::Binary(Greater, b, a) if a == x => b,
        _ => return false,
    };
    if same != x || expr(zero) != Expr::Fixed(0) {
        return false;
    }
    let scale = match expr(neg) {
        Expr::Binary(Mul, a, b) if b == x => a,
        Expr::Binary(Mul, a, b) if a == x => b,
        _ => return false,
    };
    expr(scale) == Expr::Fixed((-1.0f64).to_bits() as i64)
}

#[derive(Clone, Copy, Debug)]
struct Sum(f64, f64);

#[inline]
fn real(x: i64) -> f64 {
    f64::from_bits(x as u64)
}

impl Sum {
    #[inline]
    fn step<const COMPENSATE: bool>(&mut self, x: f64) {
        let s = self.0;
        let t = s + x;
        if COMPENSATE {
            let (large, small) = if s.abs() > x.abs() { (s, x) } else { (x, s) };
            self.1 += (large - t) + small;
        }
        self.0 = t;
    }
}
