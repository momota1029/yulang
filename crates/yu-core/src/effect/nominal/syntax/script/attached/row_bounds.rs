//! AssociatedRows.{agrees_iff,covers_iff,intersect,work}. Compare the
//! canonical operation keys. Display aliases never affect equality.
use super::{
    evidence::{Inputs, Row},
    rows::Operation,
};
use std::sync::Arc;

impl Row {
    pub(super) fn upper<'a, T: Copy>(&'a self, env: &'a impl Inputs<T>) -> Option<&'a [Operation]> {
        match self {
            Self::Fixed(xs) => Some(xs),
            Self::Child(i, k) => env.row_cap(*i, *k),
        }
    }

    pub(super) fn agrees<T: Copy>(&self, other: &Self, env: &impl Inputs<T>) -> bool {
        let value = match (self, other) {
            (Self::Fixed(a), Self::Fixed(b)) => {
                a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| key(x) == key(y))
            }
            (Self::Child(i, k), Self::Child(j, l)) if (i, k) == (j, l) => true,
            _ => self.upper(env) == Some(&[]) && other.upper(env) == Some(&[]),
        };
        #[cfg(test)]
        super::output_replay::equal(self, other, env, value);
        value
    }
}

pub(super) fn included(sent: &[Operation], upper: &[Operation]) -> bool {
    let value = scan(sent, upper, None);
    #[cfg(test)]
    super::output_replay::included(sent, upper, value);
    value
}

pub(super) fn intersect(left: &[Operation], right: &[Operation]) -> Arc<[Operation]> {
    let mut common = Vec::new();
    scan(left, right, Some(&mut common));
    #[cfg(test)]
    super::output_replay::intersection(left, right, &common);
    common.into()
}

fn key(op: &Operation) -> (u64, u64) {
    (op.parent, op.op)
}

// Contract::read sorts and deduplicates by key. With no output
// requested, an unmatched left entry ends the inclusion check.
fn scan(
    mut left: &[Operation],
    mut right: &[Operation],
    mut common: Option<&mut Vec<Operation>>,
) -> bool {
    use std::cmp::Ordering;
    let mut covered = true;
    while let ([x, xs @ ..], [y, ys @ ..]) = (left, right) {
        match key(x).cmp(&key(y)) {
            Ordering::Less => {
                if common.is_none() {
                    return false;
                }
                covered = false;
                left = xs;
            }
            Ordering::Greater => right = ys,
            Ordering::Equal => {
                if let Some(out) = &mut common {
                    out.push(x.clone());
                }
                left = xs;
                right = ys;
            }
        }
    }
    covered && left.is_empty()
}
