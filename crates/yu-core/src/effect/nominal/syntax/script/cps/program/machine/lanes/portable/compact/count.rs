//! Identity on one arm, a fixed integer increment on the other.
//! The test reads an independent bit or compares a column and a scalar.
use super::*;

pub(in super::super) fn count(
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
    let (amount, sub) = match op(change) {
        Expr::Binary(Arithmetic::Add, 0, x) | Expr::Binary(Arithmetic::Add, x, 0) => (x, false),
        Expr::Binary(Arithmetic::Sub, 0, x) => (x, true),
        _ => return None,
    };
    let amount = match op(amount) {
        Expr::Fixed(x) => x,
        Expr::Capture(i) => env[i as usize],
        _ => return None,
    };
    let delta = if sub { amount.checked_neg()? } else { amount };
    // CountSteps.within: cover every prefix, including an update
    // computed speculatively on a row that will discard it.
    let len = i64::try_from(grid.width).ok()?;
    seed.checked_add(delta.checked_mul(len)?)?;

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
    let selected = match op(cond) {
        expr @ (Expr::Column(_) | Expr::Item) => slice(expr)?.iter().filter(|&&v| v != 0).count(),
        Expr::Binary(op @ (Arithmetic::Eq | Arithmetic::Less | Arithmetic::Greater), x, y) => {
            let a = &code.nodes[x as usize];
            let b = &code.nodes[y as usize];
            Threshold::new(op, a, b, env, slice)?.hits()
        }
        _ => return None,
    };
    let selected = i64::try_from(selected).ok()?;
    let n = if invert { len - selected } else { selected };
    // CountSteps.steps. Each hit contributes the same signed value.
    seed.checked_add(delta.checked_mul(n)?)
}

impl Threshold<'_> {
    fn hits(&self) -> usize {
        #[cfg(target_arch = "x86_64")]
        if self.xs.len() >= WIDTH && is_x86_feature_detected!("avx2") {
            // SAFETY: this CPU supports AVX2.
            return unsafe { self.wide_hits() };
        }
        self.scalar_hits()
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx2")]
    fn wide_hits(&self) -> usize {
        self.scalar_hits()
    }

    #[inline(always)]
    fn scalar_hits(&self) -> usize {
        match self.kind {
            Kind::Real => self.compare_hits(|v| f64::from_bits(v as u64)),
            Kind::Int => self.compare_hits(|v| v),
            Kind::Bit => unreachable!("numeric threshold"),
        }
    }

    #[inline(always)]
    fn compare_hits<T: PartialOrd>(&self, read: impl Fn(i64) -> T) -> usize {
        let y = read(self.limit);
        let xs = self.xs.iter().copied().map(read);
        match self.op {
            Arithmetic::Eq => xs.filter(|x| *x == y).count(),
            Arithmetic::Less => xs.filter(|x| *x < y).count(),
            Arithmetic::Greater => xs.filter(|x| *x > y).count(),
            _ => unreachable!("comparison"),
        }
    }
}
