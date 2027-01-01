//! A counted fold can run without interpreting each arithmetic opcode.
//! Keep each term separate. In particular a later subtraction cannot
//! cancel an earlier overflow before the ordinary integer path sees it.
use super::*;
pub(super) mod difference;
mod series;

#[derive(Clone, Copy)]
struct Term {
    scale: i64,
    division: Option<(real::IntegerDivision, i64)>,
    subtract: bool,
}

impl Term {
    const INDEX: Self = Self {
        scale: 1,
        division: None,
        subtract: false,
    };

    #[inline(always)]
    fn apply(self, i: i64, total: i64) -> Option<i64> {
        let mut value = i.checked_mul(self.scale)?;
        if let Some((op, d)) = self.division {
            value = op.checked(value, d)?;
        }
        if self.subtract {
            total.checked_sub(value)
        } else {
            total.checked_add(value)
        }
    }
}

struct Fold {
    test: Arithmetic,
    expected: bool,
    stop: i64,
    delta: i64,
    terms: SmallVec<[Term; 4]>,
}

impl Fold {
    // The leading guard compares the index against a literal.
    // Every subsequent operation must be one checked constant, the
    // index update, or part of the next contribution to the running sum.
    fn read(path: &Path) -> Option<Self> {
        let &[next, result] = path.args.as_slice() else {
            return None;
        };
        let (guard, body) = path.ops.split_first()?;
        let Op::Guard(test, expected) = guard.op else {
            return None;
        };
        if guard.x != 0 || guard.y < 2 {
            return None;
        }
        let stop = path.values[guard.y as usize];
        let mut delta = None;
        let mut total = 1;
        let mut terms = SmallVec::new();
        let mut item = 0;
        let mut term = Term::INDEX;
        // Path allocates a fresh slot for every literal and result.
        // Only literals and fully checked constant expressions are fixed.
        let mut fixed = path.values.map(Some);
        fixed[..2].fill(None);
        for step in body {
            let Step {
                op,
                mut x,
                mut y,
                dst,
            } = *step;
            if matches!(op, Op::Mul | Op::Add) && fixed[x as usize].is_some() {
                std::mem::swap(&mut x, &mut y);
            }
            let a = fixed[x as usize];
            let b = fixed[y as usize];
            fixed[dst as usize] = None;
            if let (Some(a), Some(b)) = (a, b) {
                let value = match op {
                    Op::Add => a.checked_add(b)?,
                    Op::Sub => a.checked_sub(b)?,
                    Op::Mul => a.checked_mul(b)?,
                    Op::Divide(kind) => kind.checked(a, b)?,
                    Op::Guard(..) => return None,
                };
                fixed[dst as usize] = Some(value);
            } else if dst == next && x == 0 {
                delta = Some(match op {
                    Op::Add => b?,
                    Op::Sub => b?.checked_neg()?,
                    _ => return None,
                });
            } else if matches!(op, Op::Mul) && x == 0 && item == 0 {
                term.scale = b?;
                item = dst;
            } else if let Op::Divide(kind) = op
                && x == item
                && term.division.is_none()
            {
                term.division = Some((kind, b?));
                item = dst;
            } else if (matches!(op, Op::Add | Op::Sub) && x == total && y == item)
                || (matches!(op, Op::Add) && y == total && x == item)
            {
                term.subtract = matches!(op, Op::Sub);
                terms.push(term);
                term = Term::INDEX;
                item = 0;
                total = dst;
            } else {
                return None;
            }
        }
        if total != result || item != 0 || terms.is_empty() {
            return None;
        }
        Some(Self {
            test,
            expected,
            stop,
            delta: delta?,
            terms,
        })
    }

    #[inline]
    fn step(&self, i: i64, sum: i64) -> Option<(i64, i64)> {
        let test = match self.test {
            Arithmetic::Eq => i == self.stop,
            Arithmetic::Less => i < self.stop,
            Arithmetic::Greater => i > self.stop,
            _ => unreachable!(),
        };
        if test != self.expected {
            return None;
        }
        let next = i.checked_add(self.delta)?;
        let sum = self
            .terms
            .iter()
            .try_fold(sum, |s, term| term.apply(i, s))?;
        Some((next, sum))
    }
}

pub(super) fn run<const TRACE: bool>(path: &mut Path) -> Option<Batch<usize>> {
    let Some(fold) = Fold::read(path) else {
        return difference::run::<TRACE>(path);
    };
    let (mut i, mut sum) = (path.values[0], path.values[1]);
    if let Some((end, result, count)) = fold.series(i, sum) {
        path.values[0] = end;
        path.values[1] = result;
        return Some(Batch::Checked(if TRACE { count } else { 0 }));
    }
    let mut count = 0;
    while let Some((next, value)) = fold.step(i, sum) {
        (i, sum) = (next, value);
        if TRACE {
            count += 1;
        }
    }
    path.values[0] = i;
    path.values[1] = sum;
    Some(Batch::Checked(count))
}
