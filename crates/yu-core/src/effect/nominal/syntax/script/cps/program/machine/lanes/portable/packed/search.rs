//! A search consumes its mask exactly once. For a total comparison of
//! aligned inputs, stop at the marked item without building that mask.
use super::*;

pub(in super::super::super) fn first(
    code: &Kernel,
    grid: &Grid,
    env: &[i64; real::SLOTS],
) -> Option<usize> {
    if code.fold || code.outputs.len() != 1 || code.result() != Kind::Bit || grid.height != 1 {
        return None;
    }
    total(code)?;
    find(code, grid, env, code.outputs[0], true)
}

// Checks.transpose. Each guard may search its own column if the
// whole fold only validates, without changing the seed. A miss in
// any column replays from the first row in the original order.
pub(in super::super::super) fn check(
    code: &Kernel,
    grid: &Grid,
    env: &[i64; real::SLOTS],
) -> Option<bool> {
    if !code.fold
        || code.outputs.as_slice() != [0]
        || grid.height != 1
        || !matches!(code.nodes.last()?.op, Expr::Check(..))
    {
        return None;
    }
    for group in code
        .nodes
        .split_inclusive(|node| matches!(node.op, Expr::Check(..)))
    {
        let (last, before) = group.split_last()?;
        let Expr::Check(test, expected) = last.op else {
            return None;
        };
        total_nodes(code, before)?;
        if find(code, grid, env, test, !expected)? != grid.width {
            return Some(false);
        }
    }
    Some(true)
}

fn find(
    code: &Kernel,
    grid: &Grid,
    env: &[i64; real::SLOTS],
    mut test: Slot,
    mut wanted: bool,
) -> Option<usize> {
    use Arithmetic::*;
    let (op, x, y) = loop {
        match code.nodes[test as usize].op {
            Expr::Choose(c, a, b) => {
                match (code.nodes[a as usize].op, code.nodes[b as usize].op) {
                    (Expr::Fixed(1), Expr::Fixed(0)) => (),
                    (Expr::Fixed(0), Expr::Fixed(1)) => wanted = !wanted,
                    _ => return None,
                }
                test = c;
            }
            Expr::Not(c) => {
                wanted = !wanted;
                test = c;
            }
            Expr::Binary(op @ (Less | Greater | Eq), x, y) => break (op, x, y),
            _ => return None,
        }
    };
    let input = |i: Slot| Input::read(code.nodes[i as usize].op, grid, env);
    // Preserve subtraction even with identical operands. Infinities
    // give NaN and must fail this comparison against zero.
    if op == Eq && code.nodes[x as usize].kind == Kind::Real {
        for (diff, zero) in [(x, y), (y, x)] {
            if let Expr::Fixed(z) = code.nodes[zero as usize].op
                && f64::from_bits(z as u64) == 0.0
                && let Expr::Binary(Sub, a, b) = code.nodes[diff as usize].op
            {
                return scan(input(a)?, input(b)?, wanted, |x, y| {
                    real_word(Eq, real_word(Sub, x, y), 0) != 0
                });
            }
        }
    }
    let a = input(x)?;
    let b = input(y)?;
    // Dispatch once per comparison. Negation comes after
    // the comparison, which matters when either operand is a NaN.
    let kind = code.nodes[x as usize].kind;
    match (kind, op) {
        (Kind::Real, Less) => scan(a, b, wanted, |x, y| real_word(Less, x, y) != 0),
        (Kind::Real, Greater) => scan(a, b, wanted, |x, y| real_word(Greater, x, y) != 0),
        (Kind::Real, Eq) => scan(a, b, wanted, |x, y| real_word(Eq, x, y) != 0),
        (_, Less) => scan(a, b, wanted, |x, y| x < y),
        (_, Greater) => scan(a, b, wanted, |x, y| x > y),
        (_, Eq) => scan(a, b, wanted, |x, y| x == y),
        _ => None,
    }
}

fn scan(a: Input, b: Input, wanted: bool, compare: impl Fn(i64, i64) -> bool) -> Option<usize> {
    Some(match (a, b) {
        (Input::Many(a), Input::Many(b)) => {
            search(a.len().min(b.len()), |i| compare(a[i], b[i]) == wanted)
        }
        (Input::Many(a), Input::One(y)) => search(a.len(), |i| compare(a[i], y) == wanted),
        (Input::One(x), Input::Many(b)) => search(b.len(), |i| compare(x, b[i]) == wanted),
        _ => return None,
    })
}

// FirstMatch.append. Inspect the first two items individually: on
// unordered input even the first pair can end a search. Only total,
// side-effect-free comparisons can look past the first match.
#[inline]
fn search(n: usize, matched: impl Fn(usize) -> bool) -> usize {
    const WIDTH: usize = 8;
    let mut base = n.min(2);
    if let Some(i) = (0..base).find(|&i| matched(i)) {
        return i;
    }
    while n - base >= WIDTH {
        let mut any = false;
        for j in 0..WIDTH {
            any |= matched(base + j);
        }
        if any {
            break;
        }
        base += WIDTH;
    }
    (base..n).find(|&i| matched(i)).unwrap_or(n)
}
