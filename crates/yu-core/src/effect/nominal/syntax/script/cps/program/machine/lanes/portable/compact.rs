//! Stream a boolean expression over already checked slices. Each
//! truth-table bit says whether to copy the current word. All input
//! words stay in the original order, even across runs of false bits.
use super::*;

pub(super) fn run(
    code: &Kernel,
    grid: &Grid,
    env: &[i64; real::SLOTS],
    out: &mut Vec<i64>,
) -> Option<()> {
    let mask = code.mask()?;
    if grid.height != 1 || grid.width == 0 {
        return None;
    }
    let slice = |op| {
        let xs = match op {
            Expr::Item => {
                let Axis::Values(xs) = &grid.cols else {
                    return None;
                };
                xs.as_ref()
            }
            Expr::Column(k) => grid.columns.get(k as usize)?.as_ref(),
            _ => return None,
        };
        (xs.len() == grid.width).then_some(xs)
    };
    let mut tables = [0u8; 256];
    let mut inputs = SmallVec::<[&[i64]; 3]>::new();
    let constant = |x: i64| if x == 0 { 0 } else { !0 };
    for (i, n) in code.nodes.iter().enumerate() {
        use Expr::*;
        let bits = |k: Slot| tables[k as usize];
        tables[i] = match n.op {
            Item | Column(_) if n.kind == Kind::Bit => {
                let var = *VARIABLES.get(inputs.len())?;
                inputs.push(slice(n.op)?);
                var
            }
            Fixed(x) if n.kind == Kind::Bit => constant(x),
            Capture(k) if n.kind == Kind::Bit => constant(env[k as usize]),
            Item | Column(_) | Fixed(_) | Capture(_) => continue,
            Not(x) => !bits(x),
            Choose(c, x, y) if n.kind == Kind::Bit => (bits(c) & bits(x)) | (!bits(c) & bits(y)),
            Binary(Arithmetic::Eq, x, y) if code.nodes[x as usize].kind == Kind::Bit => {
                !(bits(x) ^ bits(y))
            }
            // A dead guard or arithmetic operation can still fail.
            _ => return None,
        };
    }
    let truth = tables[mask as usize];
    let payload = code.nodes[code.outputs[0] as usize].op;
    let (values, first) = match (&grid.cols, payload) {
        (Axis::Range(lo), Expr::Item) => (None, *lo),
        _ => (Some(slice(payload)?), 0),
    };
    if inputs.is_empty() {
        return None;
    }
    let prefix = out.len();
    let end = prefix.checked_add(grid.width)?;
    out.try_reserve_exact(grid.width).ok()?;
    out.resize(end, 0);
    let dst = &mut out[prefix..];
    let taken = match inputs.as_slice() {
        [a] => write(dst, values, first, truth, a.iter().copied()),
        [a, b] => write(
            dst,
            values,
            first,
            truth,
            a.iter().zip(*b).map(|(&x, &y)| x | (y << 1)),
        ),
        [a, b, c] => write(
            dst,
            values,
            first,
            truth,
            a.iter()
                .zip(*b)
                .zip(*c)
                .map(|((&x, &y), &z)| x | (y << 1) | (z << 2)),
        ),
        _ => unreachable!("one to three bit inputs"),
    };
    out.truncate(prefix + taken);
    Some(())
}

#[inline]
fn write(
    dst: &mut [i64],
    values: Option<&[i64]>,
    first: i64,
    truth: u8,
    keys: impl Iterator<Item = i64>,
) -> usize {
    let mut count = 0;
    for (i, key) in keys.enumerate() {
        // All three possible inputs are checked bits. The write cursor
        // can only advance by one and never exceeds the current row.
        dst[count] = match values {
            Some(xs) => xs[i],
            None => first + i as i64,
        };
        count += usize::from((truth >> key) & 1);
    }
    count
}
