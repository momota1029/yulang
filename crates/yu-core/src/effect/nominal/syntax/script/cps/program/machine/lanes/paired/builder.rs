//! A counted integer recurrence that appends one state per iteration.
//! Keep the prefix private until every source operation has succeeded.
use super::*;

mod read;

#[derive(Clone, Copy)]
enum Update {
    Add(i64),
    Sub(i64),
    Mul(i64),
    Divide(real::IntegerDivision, i64),
}

impl Update {
    #[inline]
    fn apply(self, x: i64) -> Option<i64> {
        match self {
            Self::Add(y) => x.checked_add(y),
            Self::Sub(y) => x.checked_sub(y),
            Self::Mul(y) => x.checked_mul(y),
            Self::Divide(kind, y) => kind.checked(x, y),
        }
    }
}

struct Generate {
    count: usize,
    state: usize,
    ops: SmallVec<[Update; 4]>,
    before: bool,
}

pub(super) fn run(p: &Program, constants: &[V], id: u32, output: usize, args: &[V]) -> Option<V> {
    let plan = read::body(p, constants, id, output)?;
    let V::Small(n) = args[plan.count] else {
        return None;
    };
    let V::Small(seed) = args[plan.state] else {
        return None;
    };
    let size = usize::try_from(n).ok()?;
    if !(16..=MAX_CELLS).contains(&size) {
        return None;
    }
    let mut out = Vec::with_capacity(size);
    plan.write(seed, size, &mut out)?;
    Some(super::output(out))
}

impl Generate {
    // Builder.same. Even a step that emits the *prior* state must
    // evaluate its final update, including overflow and division checks.
    fn write(&self, mut x: i64, size: usize, out: &mut Vec<i64>) -> Option<()> {
        for _ in 0..size {
            let prior = x;
            for &op in &self.ops {
                x = op.apply(x)?;
            }
            out.push(if self.before { prior } else { x });
        }
        Some(())
    }
}

#[cfg(test)]
mod tests;
