//! For each possible comparison the same side must advance and emit.
//! The two inputs need not be sorted or disjoint.
use super::{Action, Plan};

#[derive(Clone, Copy)]
pub(super) enum Choice {
    Less,
    AtMost,
    Greater,
    AtLeast,
}

fn take(action: Action) -> Option<usize> {
    match action {
        Action::Step {
            emit: Some(0),
            advance: [true, false],
        } => Some(0),
        Action::Step {
            emit: Some(1),
            advance: [false, true],
        } => Some(1),
        _ => None,
    }
}

impl Choice {
    pub(super) fn read(plan: &Plan) -> Option<Self> {
        if !matches!(plan.done, Action::Finish(_)) {
            return None;
        }
        for (i, action) in plan.single.into_iter().enumerate() {
            if !matches!(action, Action::Finish(Some(j)) if i == j) && take(action) != Some(i) {
                return None;
            }
        }
        match plan.pair.map(take) {
            [Some(0), Some(1), Some(1)] => Some(Self::Less),
            [Some(0), Some(0), Some(1)] => Some(Self::AtMost),
            [Some(1), Some(1), Some(0)] => Some(Self::Greater),
            [Some(1), Some(0), Some(0)] => Some(Self::AtLeast),
            _ => None,
        }
    }

    pub(super) fn append(self, a: &[i64], b: &[i64], out: &mut Vec<i64>) {
        match self {
            Self::Less => write(a, b, out, |x, y| x < y),
            Self::AtMost => write(a, b, out, |x, y| x <= y),
            Self::Greater => write(a, b, out, |x, y| x > y),
            Self::AtLeast => write(a, b, out, |x, y| x >= y),
        }
    }
}

// Words.consume. Each choice adds exactly one word. Both cursors start
// at the first unread element and at most one suffix is nonempty.
fn write(mut a: &[i64], mut b: &[i64], out: &mut Vec<i64>, first: impl Fn(i64, i64) -> bool) {
    while let (Some(&x), Some(&y)) = (a.first(), b.first()) {
        let left = first(x, y);
        out.push(if left { x } else { y });
        a = &a[usize::from(left)..];
        b = &b[usize::from(!left)..];
    }
    out.extend_from_slice(a);
    out.extend_from_slice(b);
}

#[cfg(test)]
mod tests;
