//! A column operation whose inputs are already packed has no need
//! for a block of intermediate words. A reduction still consumes
//! every result in order, with a rounding between the two operations.
use super::*;

pub(super) fn run(
    code: &Kernel,
    grid: &Grid,
    env: &[i64; real::SLOTS],
    mut acc: State,
    out: &mut Vec<i64>,
) -> Option<State> {
    if grid.height != 1 || grid.width == 0 || code.outputs.len() != 1 || code.result() != Kind::Real
    {
        return None;
    }
    // Retain *all* guards and fallible instructions, including those
    // whose value is dead. Only real arithmetic is total on this edge.
    if !code.nodes.iter().all(|node| match node.op {
        Expr::Seed(_) | Expr::Column(_) | Expr::Item | Expr::Capture(_) | Expr::Fixed(_) => true,
        Expr::Binary(..) => node.kind == Kind::Real,
        _ => false,
    }) {
        return None;
    }
    let get = |i: Slot| code.nodes[i as usize].op;
    let read = |i| {
        let n = &code.nodes[i as usize];
        if n.kind != Kind::Real {
            return None;
        }
        let xs = match n.op {
            Expr::Column(k) => grid.columns.get(k as usize)?.as_ref(),
            Expr::Item => {
                let Axis::Values(xs) = &grid.cols else {
                    return None;
                };
                xs.as_ref()
            }
            Expr::Fixed(x) => return Some(Input::One(x)),
            Expr::Capture(k) => return Some(Input::One(env[k as usize])),
            _ => return None,
        };
        (xs.len() == grid.width).then_some(Input::Many(xs))
    };
    let Expr::Binary(op, x, y) = get(code.outputs[0]) else {
        return None;
    };
    if code.fold {
        let reverse = y == 0;
        if (x == 0) == reverse {
            return None;
        }
        let term = if reverse { x } else { y };
        let data = match get(term) {
            Expr::Binary(inner, a, b) => {
                let (Input::Many(left), Input::Many(right)) = (read(a)?, read(b)?) else {
                    return None;
                };
                ordered::Real::Pairs { inner, left, right }
            }
            _ => {
                let Input::Many(xs) = read(term)? else {
                    return None;
                };
                ordered::Real::Total(xs)
            }
        };
        acc[0] = data.run(op, reverse, acc[0])?;
    } else {
        let pair = (read(x)?, read(y)?);
        out.try_reserve_exact(grid.width).ok()?;
        match pair {
            (Input::Many(a), Input::Many(b)) => {
                map(op, a.iter().copied().zip(b.iter().copied()), out)
            }
            (Input::One(a), Input::Many(b)) => map(op, b.iter().map(|&y| (a, y)), out),
            (Input::Many(a), Input::One(b)) => map(op, a.iter().map(|&x| (x, b)), out),
            _ => return None,
        }
    }
    Some(acc)
}

enum Input<'a> {
    One(i64),
    Many(&'a [i64]),
}

#[inline]
fn map(op: Arithmetic, values: impl Iterator<Item = (i64, i64)>, out: &mut Vec<i64>) {
    use Arithmetic::*;
    match op {
        Add => out.extend(values.map(|(x, y)| real_word(Add, x, y))),
        Sub => out.extend(values.map(|(x, y)| real_word(Sub, x, y))),
        Mul => out.extend(values.map(|(x, y)| real_word(Mul, x, y))),
        Div => out.extend(values.map(|(x, y)| real_word(Div, x, y))),
        _ => unreachable!("a comparison returns a bit"),
    }
}

#[cfg(test)]
mod tests;
