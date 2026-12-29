//! A column operation whose inputs are already packed has no need
//! for a block of intermediate words. A reduction still consumes
//! every result in order, with a rounding between the two operations.
use super::*;
mod residual;
mod search;
pub(in super::super) use search::{check, first};

// Finish the plan for all fields before reading any elements. An
// independent field can stream through the original operands alone.
// A dependent one needs the earlier field's old and new values.
pub(in super::super) fn fields(
    code: &Kernel,
    grid: &Grid,
    mut acc: State,
    columns: &exact::Columns,
) -> Option<(State, Route)> {
    if code.carried() == 0
        || grid.height != 1
        || grid.width == 0
        || !code.nodes[..code.carried()]
            .iter()
            .all(|n| n.kind == Kind::Real)
    {
        return None;
    }
    if code.carried() == 1 {
        return residual::plain(code, grid, acc, columns);
    }
    total(code)?;
    let mut fields = SmallVec::<[_; MAX_FIELDS]>::new();
    for (i, &out) in code.outputs.iter().enumerate() {
        let (op, reverse, input) = code.update(i as Slot, out)?;
        let Some(values) = (match input {
            scans::Input::Direct(id) => term(code, grid, id),
            _ => None,
        }) else {
            return residual::run(code, grid, acc, i, columns);
        };
        fields.push((op, reverse, values));
    }
    for (seed, (op, reverse, values)) in acc.iter_mut().zip(fields) {
        *seed = values.run(op, reverse, *seed)?;
    }
    Some((acc, Route::Streamed(0)))
}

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
    total(code)?;
    if code.fold {
        let result = code.outputs[0];
        acc[0] = if let Some((op, reverse, scans::Input::Direct(x))) = code.update(0, result) {
            term(code, grid, x)?.run(op, reverse, acc[0])?
        } else {
            successive(code, grid, result, acc[0])?
        };
        return Some(acc);
    }
    let Expr::Binary(op, x, y) = code.nodes[code.outputs[0] as usize].op else {
        return None;
    };
    let read = |i: Slot| {
        let n = &code.nodes[i as usize];
        if n.kind != Kind::Real {
            return None;
        }
        Input::read(n.op, grid, env)
    };
    let pair = (read(x)?, read(y)?);
    out.try_reserve_exact(grid.width).ok()?;
    match pair {
        (Input::Many(a), Input::Many(b)) => map(op, a.iter().copied().zip(b.iter().copied()), out),
        (Input::One(a), Input::Many(b)) => map(op, b.iter().map(|&y| (a, y)), out),
        (Input::Many(a), Input::One(b)) => map(op, a.iter().map(|&x| (x, b)), out),
        _ => return None,
    }
    Some(acc)
}

// A row can update the seed twice. Keep both source operand
// orders, even when the new running value is on the right.
fn successive(code: &Kernel, grid: &Grid, out: Slot, seed: i64) -> Option<i64> {
    let Expr::Binary(op, x, y) = code.nodes[out as usize].op else {
        return None;
    };
    let (mid, last, reverse) = if code.nodes[x as usize].uses.seed {
        (x, y, false)
    } else {
        (y, x, true)
    };
    let (inner, flip, scans::Input::Direct(first)) = code.update(0, mid)? else {
        return None;
    };
    ordered::Real::Updates {
        inner,
        flip,
        first: column(code, grid, first)?,
        last: column(code, grid, last)?,
    }
    .run(op, reverse, seed)
}

// Zip the actual logical operands without first materializing a
// reversed column (FacingColumns.pair). Preserve left/right order.
pub(in super::super) fn facing(code: &Kernel, grid: &Grid, backwards: u32) -> Option<Vec<i64>> {
    if code.fold || code.mask().is_some() || code.result() != Kind::Real || grid.height != 1 {
        return None;
    }
    let Expr::Binary(op, x, y) = code.nodes[code.outputs[0] as usize].op else {
        return None;
    };
    let read = |i: Slot| {
        let Expr::Column(k) = code.nodes[i as usize].op else {
            return None;
        };
        Some((column(code, grid, i)?, backwards & (1 << k) != 0))
    };
    let (left, a) = read(x)?;
    let (right, b) = read(y)?;
    total(code)?;
    let mut out = Vec::new();
    out.try_reserve_exact(grid.width).ok()?;
    let n = grid.width;
    #[cfg(target_arch = "x86_64")]
    if n >= WIDTH && std::is_x86_feature_detected!("avx2") {
        // SAFETY: the current CPU supports AVX2.
        unsafe {
            match (a, b) {
                (true, false) => opposite::run::<true, false>(op, left, right, &mut out),
                (false, true) => opposite::run::<false, true>(op, left, right, &mut out),
                (true, true) => opposite::run::<true, true>(op, left, right, &mut out),
                (false, false) => (),
            }
        }
    }
    // The full operands are checked by column. Use the same word
    // operation for a short tail, or for every row without AVX2.
    for i in out.len()..n {
        let j = n - 1 - i;
        out.push(real_word(
            op,
            left[if a { j } else { i }],
            right[if b { j } else { i }],
        ));
    }
    Some(out)
}

#[cfg(target_arch = "x86_64")]
mod opposite;

enum Input<'a> {
    One(i64),
    Many(&'a [i64]),
}

impl<'a> Input<'a> {
    fn read(op: Expr, grid: &'a Grid, env: &[i64; real::SLOTS]) -> Option<Self> {
        Some(match op {
            Expr::Fixed(v) => Self::One(v),
            Expr::Capture(k) => Self::One(env[k as usize]),
            _ => Self::Many(values(grid, op)?),
        })
    }
}

// No unselected or dead instruction may carry a guard, integer
// overflow or a conversion that could force scalar replay.
fn total(code: &Kernel) -> Option<()> {
    total_nodes(code, &code.nodes)
}

fn total_nodes(code: &Kernel, nodes: &[Node]) -> Option<()> {
    for node in nodes {
        match node.op {
            Expr::Seed(_)
            | Expr::Column(_)
            | Expr::Item
            | Expr::Capture(_)
            | Expr::Fixed(_)
            | Expr::Choose(..)
            | Expr::Not(_) => (),
            Expr::Binary(Arithmetic::Eq | Arithmetic::Less | Arithmetic::Greater, ..) => (),
            Expr::Binary(_, x, _) if code.nodes[x as usize].kind == Kind::Real => (),
            _ => return None,
        }
    }
    Some(())
}

fn column<'a>(code: &Kernel, grid: &'a Grid, i: Slot) -> Option<&'a [i64]> {
    let node = code.nodes[i as usize];
    if node.kind != Kind::Real {
        return None;
    }
    values(grid, node.op)
}

fn values<'a>(grid: &'a Grid, op: Expr) -> Option<&'a [i64]> {
    let xs = match op {
        Expr::Column(k) => grid.columns.get(k as usize)?,
        Expr::Item => {
            let Axis::Values(xs) = &grid.cols else {
                return None;
            };
            xs
        }
        _ => return None,
    };
    (xs.len() == grid.width).then_some(xs.as_ref())
}

fn term<'a>(code: &Kernel, grid: &'a Grid, id: Slot) -> Option<ordered::Real<'a>> {
    Some(match code.nodes[id as usize].op {
        Expr::Binary(inner, a, b) => ordered::Real::Pairs {
            inner,
            left: column(code, grid, a)?,
            right: column(code, grid, b)?,
        },
        _ => ordered::Real::Total(column(code, grid, id)?),
    })
}

pub(in super::super) fn map(
    op: Arithmetic,
    values: impl ExactSizeIterator<Item = (i64, i64)>,
    out: &mut Vec<i64>,
) {
    use Arithmetic::*;
    match op {
        Add => append(values.map(|(x, y)| real_word(Add, x, y)), out),
        Sub => append(values.map(|(x, y)| real_word(Sub, x, y)), out),
        Mul => append(values.map(|(x, y)| real_word(Mul, x, y)), out),
        Div => append(values.map(|(x, y)| real_word(Div, x, y)), out),
        _ => unreachable!("a comparison returns a bit"),
    }
}

// Select the vector width at the point where independent results are
// written. The producer supplies the original arithmetic and rounding.
pub(in super::super) fn append(values: impl ExactSizeIterator<Item = i64>, out: &mut Vec<i64>) {
    #[cfg(target_arch = "x86_64")]
    if values.len() >= WIDTH && std::is_x86_feature_detected!("avx2") {
        // SAFETY: this CPU supports every instruction emitted in wide.
        return unsafe { wide(values, out) };
    }
    out.extend(values)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
fn wide(values: impl Iterator<Item = i64>, out: &mut Vec<i64>) {
    out.extend(values)
}

#[cfg(test)]
mod tests;
