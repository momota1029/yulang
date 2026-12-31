//! OrderedCalls.schedule_eq. With only forward and self edges, the
//! transpose finishes in vertex order. The second pass therefore
//! visits singletons in reverse vertex order, including for diagnostics.
//! This view is only for scheduling with no pending publication sites.
use super::Group;
use std::borrow::Cow;

pub(crate) enum Schedule<'a> {
    Reverse(usize),
    Groups(Cow<'a, [Group]>),
}

pub(crate) enum Members<'a> {
    One(usize),
    Group(&'a [usize]),
}

impl AsRef<[usize]> for Members<'_> {
    fn as_ref(&self) -> &[usize] {
        match self {
            Self::One(i) => std::slice::from_ref(i),
            Self::Group(row) => row,
        }
    }
}

impl<'a> Schedule<'a> {
    // Read the original rows directly, even when their entries include
    // call arguments and results. No temporary adjacency lists.
    pub(crate) fn ordered<'r, R, I>(rows: &'r [R], targets: impl Fn(&'r R) -> I) -> Option<Self>
    where
        I: Iterator<Item = usize>,
    {
        #[cfg(test)]
        if super::replay::start().is_some() {
            // The replay records both passes of the generated partition.
            return None;
        }
        let n = rows.len();
        rows.iter()
            .enumerate()
            .all(|(i, row)| targets(row).all(|j| i <= j && j < n))
            .then_some(Self::Reverse(n))
    }

    // Borrow only the cache. Callers may discover new edges during a
    // solve and rebuild the schedule on the next iteration.
    #[cfg(any(feature = "syntax", test))]
    pub(crate) fn new(edges: &[impl AsRef<[usize]>], cached: Option<&'a [Group]>) -> Self {
        if let Some(groups) = cached {
            return Self::Groups(Cow::Borrowed(groups));
        }
        Self::ordered(edges, |row| row.as_ref().iter().copied()).unwrap_or_else(|| {
            Self::Groups(Cow::Owned(
                super::partition(edges, std::iter::empty()).members,
            ))
        })
    }

    pub(crate) fn iter(&self) -> impl ExactSizeIterator<Item = Members<'_>> {
        let count = match self {
            Self::Reverse(n) => *n,
            Self::Groups(groups) => groups.len(),
        };
        (0..count).map(move |id| match self {
            Self::Reverse(n) => Members::One(n - 1 - id),
            Self::Groups(groups) => Members::Group(&groups[id]),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_member_order_including_self_calls_duplicates_and_cache_hits() {
        for bits in 0..512 {
            let mut edges = [vec![], vec![], vec![]];
            for (i, row) in edges.iter_mut().enumerate() {
                for j in (0..3).rev() {
                    if bits & (1 << (3 * i + j)) != 0 {
                        row.extend([j, j]);
                    }
                }
            }
            let expected = super::super::partition(&edges, std::iter::empty()).members;
            let order = Schedule::new(&edges, None);
            let forward = edges
                .iter()
                .enumerate()
                .all(|(i, r)| r.iter().all(|&j| i <= j));
            assert_eq!(matches!(order, Schedule::Reverse(_)), forward);
            let cached = Schedule::new(&edges, Some(&expected));
            assert!(matches!(cached, Schedule::Groups(Cow::Borrowed(_))));
            for schedule in [order, cached] {
                assert_eq!(schedule.iter().len(), expected.len());
                for (group, row) in schedule.iter().zip(&expected) {
                    assert_eq!(group.as_ref(), row.as_slice());
                }
            }
        }
    }

    #[test]
    fn empty_and_invalid_targets_are_distinct() {
        let empty: [Vec<usize>; 0] = [];
        assert_eq!(Schedule::new(&empty, None).iter().len(), 0);
        assert!(Schedule::ordered(&[vec![1]], |row| row.iter().copied()).is_none());
    }
}
