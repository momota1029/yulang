//! Fresh.ProductCoverage.Matrix.balance and selected. Sweep inclusive
//! ranges in a non-final column. Each alternative contributes its own
//! start and stop. Emit once per boundary, using only the live tails.
#[cfg(test)]
use super::Test;
use super::{Atom, Field, Group, Matrix};
use num_bigint::BigInt;
use std::collections::BTreeMap;

// None is a completed row. Its presence covers the entire suffix.
type Tail = Option<(usize, usize)>;
type Counts = BTreeMap<Tail, usize>;

struct Event {
    at: BigInt,
    tail: Tail,
    start: bool,
}

pub(super) fn split(matrix: &Matrix<'_>, group: &Group, key: &[Field], work: &mut Vec<Group>) {
    let mut active = Counts::new();
    let mut events = Vec::new();
    for &(i, j) in group.iter() {
        let test = &matrix.rows[i][j];
        if test.path != key {
            // No test in this column. Keep the offset for the next one.
            *active.entry(Some((i, j))).or_default() += 1;
            continue;
        }
        let tail = matrix.next(i, j + 1);
        let Some(pattern) = &test.pattern else {
            *active.entry(tail).or_default() += 1;
            continue;
        };
        for choice in &pattern.choices {
            let Atom::Int { lo, hi } = choice else {
                unreachable!()
            };
            if matches!((lo, hi), (Some(l), Some(h)) if l > h) {
                continue;
            }
            if let Some(n) = lo {
                events.push(Event {
                    at: n.clone(),
                    tail,
                    start: true,
                });
            } else {
                *active.entry(tail).or_default() += 1;
            }
            if let Some(n) = hi {
                events.push(Event {
                    at: n + 1,
                    tail,
                    start: false,
                });
            }
        }
    }
    events.sort_unstable_by(|a, b| a.at.cmp(&b.at));
    // The region below the first event is a real input, including
    // when no range is active there. Absence is checked separately.
    emit(&active, work);
    for batch in events.chunk_by(|a, b| a.at == b.at) {
        for event in batch {
            if event.start {
                *active.entry(event.tail).or_default() += 1;
            } else {
                let count = active.get_mut(&event.tail).expect("stop after start");
                *count -= 1;
                if *count == 0 {
                    active.remove(&event.tail);
                }
            }
        }
        emit(&active, work);
    }
}

fn emit(active: &Counts, work: &mut Vec<Group>) {
    if !active.contains_key(&None) {
        work.push(active.keys().copied().flatten().collect());
    }
}

#[cfg(test)]
mod tests {
    use super::super::Pattern;
    use super::*;
    use std::collections::BTreeSet;

    fn test(index: usize, choices: Vec<Atom>) -> Test {
        Test {
            path: vec![Field::Index(index)],
            pattern: Some(Pattern {
                choices,
                binders: Vec::new(),
            }),
            site: None,
            absent: false,
            alternatives: None,
        }
    }

    #[test]
    fn sweep_preserves_exact_sets_of_unfinished_rows() {
        // Every possible finite boundary lies in [-1, 2]. Enumerate
        // real inputs on both sides, independently of the event table.
        let bounds = [None, Some(-1), Some(0), Some(1)];
        let spans = bounds
            .into_iter()
            .flat_map(|lo| bounds.map(|hi| (lo, hi)))
            .filter(|&(l, h)| l.is_some() || h.is_some())
            .collect::<Vec<_>>();
        let atom = |(l, h): (Option<i32>, Option<i32>)| Atom::Int {
            lo: l.map(BigInt::from),
            hi: h.map(BigInt::from),
        };
        for &a in &spans {
            for &b in &spans {
                for &c in &spans {
                    let tail = || test(1, vec![Atom::Bit(true)]);
                    let rows = vec![
                        vec![test(0, vec![atom(a), atom(b)]), tail()],
                        vec![tail()],
                        vec![test(0, vec![atom(c)])],
                    ];
                    let mut work = Vec::new();
                    split(
                        &Matrix::new(&rows),
                        &Group::from([(0, 0), (1, 0), (2, 0)]),
                        &[Field::Index(0)],
                        &mut work,
                    );
                    let actual = work.into_iter().collect::<BTreeSet<_>>();
                    let mut expected = BTreeSet::new();
                    for x in -2..=2 {
                        let hit = |(lo, hi): (Option<i32>, Option<i32>)| {
                            lo.is_none_or(|l| l <= x) && hi.is_none_or(|h| x <= h)
                        };
                        if !hit(c) {
                            expected.insert(if hit(a) || hit(b) {
                                Group::from([(0, 1), (1, 0)])
                            } else {
                                Group::from([(1, 0)])
                            });
                        }
                    }
                    assert_eq!(actual, expected, "{a:?}, {b:?}, {c:?}");
                }
            }
        }
    }
}
