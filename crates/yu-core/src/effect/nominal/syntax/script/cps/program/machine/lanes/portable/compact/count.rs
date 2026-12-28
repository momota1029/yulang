//! Identity on one arm, an arithmetic update on the other.
//! The test reads an independent bit or compares a column and a scalar.
use super::*;

pub(in super::super) fn conditional(
    code: &Kernel,
    grid: &Grid,
    env: &[i64; real::SLOTS],
    seed: i64,
) -> Option<i64> {
    if grid.height != 1 || grid.width == 0 {
        return None;
    }
    let op = |x: Slot| code.nodes[x as usize].op;
    let out = code.outputs[0];
    let Expr::Choose(mut cond, yes, no) = op(out) else {
        return None;
    };
    let (change, mut invert) = match (yes, no) {
        (x, 0) => (x, false),
        (0, x) => (x, true),
        _ => return None,
    };
    let (update, amount, reverse) = match op(change) {
        Expr::Binary(update, 0, x) => (update, x, false),
        Expr::Binary(update, x, 0) => (update, x, true),
        _ => return None,
    };
    while let Expr::Not(bit) = op(cond) {
        cond = bit;
        invert = !invert;
    }
    for (i, n) in code.nodes.iter().enumerate() {
        match n.op {
            Expr::Seed(0)
            | Expr::Fixed(_)
            | Expr::Capture(_)
            | Expr::Column(_)
            | Expr::Item
            | Expr::Not(_) => (),
            _ if i == out as usize || i == change as usize || i == cond as usize => (),
            // A dead operation may still require replay.
            _ => return None,
        }
    }
    let slice = |op| words(grid, op);
    let test = match op(cond) {
        expr @ (Expr::Column(_) | Expr::Item) => Test::Bits(slice(expr)?),
        Expr::Binary(op @ (Arithmetic::Eq | Arithmetic::Less | Arithmetic::Greater), x, y) => {
            let a = &code.nodes[x as usize];
            let b = &code.nodes[y as usize];
            Test::Threshold(Threshold::new(op, a, b, env, slice)?)
        }
        _ => return None,
    };
    if code.result() == Kind::Real {
        let Test::Threshold(t) = test else {
            return None;
        };
        if t.kind != Kind::Real || !std::ptr::eq(t.xs, slice(op(amount))?) {
            return None;
        }
        return ordered::Real::Tested {
            values: t.xs,
            cmp: t.op,
            limit: t.limit,
            when: !invert,
        }
        .run(update, reverse, seed);
    }
    let sub = match update {
        Arithmetic::Add => false,
        Arithmetic::Sub if !reverse => true,
        _ => return None,
    };
    let len = i64::try_from(grid.width).ok()?;
    let fixed = match op(amount) {
        Expr::Fixed(x) => Some(x),
        Expr::Capture(i) => Some(env[i as usize]),
        Expr::Item if matches!(grid.cols, Axis::Range(_)) => None,
        _ => return None,
    };
    if let Some(amount) = fixed {
        // CountSteps.within and steps. Cover all prefixes, then count
        // the bits before applying the signed increment.
        let delta = if sub { amount.checked_neg()? } else { amount };
        seed.checked_add(delta.checked_mul(len)?)?;
        let selected = test.sum::<false>(0, false);
        let n = if invert { len - selected } else { selected };
        return seed.checked_add(delta.checked_mul(n)?);
    }
    // IndexSum.total and within. Every partial sum, and the candidate
    // on a row that discards it, has magnitude at most this distance
    // from the seed. Either endpoint may have the largest magnitude.
    let Axis::Range(first) = grid.cols else {
        return None;
    };
    let last = first.checked_add(len - 1)?;
    let bound = first.checked_abs()?.max(last.checked_abs()?);
    let distance = len.checked_mul(bound)?;
    seed.checked_add(distance)?;
    seed.checked_sub(distance)?;
    let total = test.sum::<true>(first, invert);
    if sub {
        seed.checked_sub(total)
    } else {
        seed.checked_add(total)
    }
}

enum Test<'a> {
    Bits(&'a [i64]),
    Threshold(Threshold<'a>),
}

impl Test<'_> {
    fn sum<const INDEX: bool>(&self, first: i64, invert: bool) -> i64 {
        match self {
            Self::Bits(xs) => collect::<INDEX>(xs, first, invert, |x| x != 0),
            Self::Threshold(test) => {
                #[cfg(target_arch = "x86_64")]
                if test.xs.len() >= WIDTH && is_x86_feature_detected!("avx2") {
                    // SAFETY: this CPU supports AVX2.
                    return unsafe { test.wide_sum::<INDEX>(first, invert) };
                }
                test.scalar_sum::<INDEX>(first, invert)
            }
        }
    }
}

#[inline(always)]
fn collect<const INDEX: bool>(
    xs: &[i64],
    first: i64,
    invert: bool,
    test: impl Fn(i64) -> bool,
) -> i64 {
    if INDEX {
        xs.iter()
            .enumerate()
            .map(|(i, &x)| {
                if test(x) != invert {
                    first + i as i64
                } else {
                    0
                }
            })
            .sum()
    } else {
        xs.iter().filter(|&&x| test(x)).count() as i64
    }
}

impl Threshold<'_> {
    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx2")]
    fn wide_sum<const INDEX: bool>(&self, first: i64, invert: bool) -> i64 {
        self.scalar_sum::<INDEX>(first, invert)
    }

    #[inline(always)]
    fn scalar_sum<const INDEX: bool>(&self, first: i64, invert: bool) -> i64 {
        match self.kind {
            Kind::Real => self.compare_sum::<INDEX, _>(first, invert, |v| f64::from_bits(v as u64)),
            Kind::Int => self.compare_sum::<INDEX, _>(first, invert, |v| v),
            Kind::Bit => unreachable!("numeric threshold"),
        }
    }

    #[inline(always)]
    fn compare_sum<const INDEX: bool, T: PartialOrd>(
        &self,
        first: i64,
        invert: bool,
        read: impl Fn(i64) -> T,
    ) -> i64 {
        let y = read(self.limit);
        match self.op {
            Arithmetic::Eq => collect::<INDEX>(self.xs, first, invert, |x| read(x) == y),
            Arithmetic::Less => collect::<INDEX>(self.xs, first, invert, |x| read(x) < y),
            Arithmetic::Greater => collect::<INDEX>(self.xs, first, invert, |x| read(x) > y),
            _ => unreachable!("comparison"),
        }
    }
}
