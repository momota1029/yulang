//! Stream a boolean expression over already checked slices. Each
//! truth-table bit says whether to copy the current word. All input
//! words stay in the original order, even across runs of false bits.
use super::*;

mod count;
#[cfg(target_arch = "x86_64")]
mod wide;
pub(super) use count::conditional;

fn words<'a>(grid: &'a Grid, op: Expr) -> Option<&'a [i64]> {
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
}

#[cfg(all(feature = "jit", target_arch = "x86_64"))]
pub(in super::super) fn prefer_wide(
    code: &Kernel,
    grid: &Grid,
    env: &[i64; real::SLOTS],
    out: &mut Vec<i64>,
) -> Option<()> {
    if grid.width < 16 || !is_x86_feature_detected!("avx2") || !is_x86_feature_detected!("popcnt") {
        return None;
    }
    select(code, grid, env, out, true)
}

pub(super) fn run(
    code: &Kernel,
    grid: &Grid,
    env: &[i64; real::SLOTS],
    out: &mut Vec<i64>,
) -> Option<()> {
    select(code, grid, env, out, false)
}

fn select(
    code: &Kernel,
    grid: &Grid,
    env: &[i64; real::SLOTS],
    out: &mut Vec<i64>,
    wide_only: bool,
) -> Option<()> {
    let mask = code.mask()?;
    if grid.height != 1 || grid.width == 0 {
        return None;
    }
    let slice = |op| words(grid, op);
    let mut tables = [0u8; 256];
    let mut inputs = SmallVec::<[&[i64]; 3]>::new();
    let mut threshold = None;
    let constant = |x: i64| if x == 0 { 0 } else { !0 };
    for (i, n) in code.nodes.iter().enumerate() {
        use Expr::*;
        let bits = |k: Slot| tables[k as usize];
        tables[i] = match n.op {
            Item | Column(_) if n.kind == Kind::Bit && threshold.is_none() => {
                let var = *VARIABLES.get(inputs.len())?;
                inputs.push(slice(n.op)?);
                var
            }
            Fixed(x) if n.kind == Kind::Bit => constant(x),
            Capture(k) if n.kind == Kind::Bit => constant(env[k as usize]),
            Item | Column(_) | Fixed(_) | Capture(_) if n.kind != Kind::Bit => continue,
            Not(x) => !bits(x),
            Choose(c, x, y) if n.kind == Kind::Bit => (bits(c) & bits(x)) | (!bits(c) & bits(y)),
            Binary(Arithmetic::Eq, x, y) if code.nodes[x as usize].kind == Kind::Bit => {
                !(bits(x) ^ bits(y))
            }
            Binary(op @ (Arithmetic::Eq | Arithmetic::Less | Arithmetic::Greater), x, y)
                if threshold.is_none() && inputs.is_empty() =>
            {
                // Like a bit column, a total comparison supplies one
                // variable. The table retains any surrounding negation.
                let a = &code.nodes[x as usize];
                let b = &code.nodes[y as usize];
                threshold = Some(Threshold::new(op, a, b, env, slice)?);
                VARIABLES[0]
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
    if threshold.is_none() && inputs.is_empty() {
        return None;
    }
    // Leave other masks, including constant truth tables, to the caller.
    if wide_only && (threshold.is_none() || !matches!(truth & 3, 1 | 2)) {
        return None;
    }
    out.try_reserve_exact(grid.width).ok()?;
    let rows = Rows {
        dst: out,
        values,
        first,
        truth,
    };
    match (threshold, inputs.as_slice()) {
        (Some(test), []) => rows.threshold(test),
        (None, [a]) => rows.write(a.iter().copied()),
        (None, [a, b]) => rows.write(a.iter().zip(*b).map(|(&x, &y)| x | (y << 1))),
        (None, [a, b, c]) => rows.write(
            a.iter()
                .zip(*b)
                .zip(*c)
                .map(|((&x, &y), &z)| x | (y << 1) | (z << 2)),
        ),
        _ => unreachable!("one threshold or one to three bit inputs"),
    }
    Some(())
}

struct Threshold<'a> {
    kind: Kind,
    op: Arithmetic,
    xs: &'a [i64],
    limit: i64,
}

impl<'a> Threshold<'a> {
    fn new(
        op: Arithmetic,
        a: &Node,
        b: &Node,
        env: &[i64; real::SLOTS],
        slice: impl Fn(Expr) -> Option<&'a [i64]>,
    ) -> Option<Self> {
        if a.kind != b.kind || a.kind == Kind::Bit {
            return None;
        }
        let literal = |op| match op {
            Expr::Fixed(x) => Some(x),
            Expr::Capture(k) => Some(env[k as usize]),
            _ => None,
        };
        let (op, xs, limit) = if let Some(c) = literal(b.op) {
            (op, slice(a.op)?, c)
        } else {
            // Interchange the operands. Negating the comparison
            // instead would give the wrong answer for NaN.
            let swapped = match op {
                Arithmetic::Less => Arithmetic::Greater,
                Arithmetic::Greater => Arithmetic::Less,
                _ => op,
            };
            (swapped, slice(b.op)?, literal(a.op)?)
        };
        Some(Self {
            kind: a.kind,
            op,
            xs,
            limit,
        })
    }
}

struct Rows<'a> {
    dst: &'a mut Vec<i64>,
    values: Option<&'a [i64]>,
    first: i64,
    truth: u8,
}

impl Rows<'_> {
    fn threshold(self, test: Threshold<'_>) {
        #[cfg(target_arch = "x86_64")]
        if test.xs.len() >= 16
            && matches!(self.truth & 3, 1 | 2)
            && is_x86_feature_detected!("avx2")
            && is_x86_feature_detected!("popcnt")
        {
            // SAFETY: both features are checked on this CPU.
            return unsafe { wide::run(self, test) };
        }
        self.scalar(test)
    }

    fn scalar(self, test: Threshold<'_>) {
        match test.kind {
            Kind::Real => self.compare(test, |x| f64::from_bits(x as u64)),
            Kind::Int => self.compare(test, |x| x),
            Kind::Bit => unreachable!("numeric threshold"),
        }
    }

    fn compare<T: PartialOrd>(self, test: Threshold<'_>, read: impl Fn(i64) -> T) {
        let y = read(test.limit);
        let xs = test.xs.iter().copied().map(read);
        match test.op {
            Arithmetic::Eq => self.write(xs.map(|x| i64::from(x == y))),
            Arithmetic::Less => self.write(xs.map(|x| i64::from(x < y))),
            Arithmetic::Greater => self.write(xs.map(|x| i64::from(x > y))),
            _ => unreachable!("comparison"),
        }
    }

    #[inline]
    fn write(self, keys: impl Iterator<Item = i64>) {
        let prefix = self.dst.len();
        let dst = self.dst.spare_capacity_mut();
        let mut count = 0;
        for (i, key) in keys.enumerate() {
            dst[count].write(match self.values {
                Some(xs) => xs[i],
                None => self.first + i as i64,
            });
            count += usize::from((self.truth >> key) & 1);
        }
        // SAFETY: count advances only after the checked write at that
        // index. The first count spare slots have all been initialized
        // and the original prefix was never overwritten. See RowPrefix.
        unsafe { self.dst.set_len(prefix + count) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn either_result_of_a_comparison_can_keep_or_discard_the_row() {
        for n in [
            0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 31, 32, 33, 127, 128, 129, 1027,
        ] {
            let data: Vec<_> = (0..n).map(|i| i64::MIN + i as i64).collect();
            for truth in 0..4 {
                for values in [Some(data.as_slice()), None] {
                    let mut out = vec![-27i64, 63];
                    let mut expected = out.clone();
                    out.reserve_exact(n);
                    let first = -8819;
                    let bits = (0..n).map(|i| i % 5 < 2);
                    for (i, yes) in bits.clone().enumerate() {
                        if (truth >> u8::from(yes)) & 1 != 0 {
                            expected.push(values.map_or(first + i as i64, |xs| xs[i]));
                        }
                    }
                    Rows {
                        dst: &mut out,
                        values,
                        first,
                        truth,
                    }
                    .write(bits.map(i64::from));
                    assert_eq!(out, expected);
                }
            }
        }
    }
    #[test]
    fn four_row_selection_preserves_every_mask_and_tail() {
        let mut bits = vec![];
        for mask in 0..16 {
            for i in 0..4 {
                bits.push((mask >> i) & 1);
            }
        }
        bits.extend([0, 1, 1]);
        for (kind, words, limits) in [
            (
                Kind::Int,
                [i64::MIN, i64::MAX, -1, 0, 1],
                [0, i64::MIN, i64::MAX],
            ),
            (
                Kind::Real,
                [f64::NEG_INFINITY, f64::INFINITY, -0.0, 0.0, f64::NAN].map(|x| x.to_bits() as i64),
                [0, (-0.0f64).to_bits() as i64, f64::NAN.to_bits() as i64],
            ),
        ] {
            let data: Vec<_> = (0..bits.len()).map(|i| words[i % 5]).collect();
            let two: Vec<_> = bits.iter().map(|&i| words[i]).collect();
            for n in 64..=67 {
                for xs in [&data[..n], &two[..n]] {
                    for values in [Some(&data[..n]), Some(xs), None] {
                        for op in [Arithmetic::Eq, Arithmetic::Less, Arithmetic::Greater] {
                            for limit in limits {
                                for truth in 0..4 {
                                    let collect = |wide| {
                                        let mut out = vec![23, -9, 8];
                                        out.reserve_exact(n);
                                        let rows = Rows {
                                            dst: &mut out,
                                            truth,
                                            values,
                                            first: -43,
                                        };
                                        let test = Threshold {
                                            kind,
                                            op,
                                            xs,
                                            limit,
                                        };
                                        if wide {
                                            rows.threshold(test);
                                        } else {
                                            rows.scalar(test);
                                        }
                                        out
                                    };
                                    assert_eq!(collect(true), collect(false));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}
