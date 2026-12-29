//! A search consumes its mask exactly once. For a total comparison of
//! aligned inputs, stop at the marked item without building that mask.
use super::*;

pub(in super::super::super) fn first(
    code: &Kernel,
    grid: &Grid,
    env: &[i64; real::SLOTS],
) -> Option<usize> {
    use Arithmetic::*;
    if code.fold || code.outputs.len() != 1 || code.result() != Kind::Bit || grid.height != 1 {
        return None;
    }
    total(code)?;
    let mut test = code.outputs[0];
    let mut wanted = true;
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
