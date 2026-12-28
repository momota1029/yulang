//! §3b.4, §3b.6. Each projected list alternative tests its own
//! length and elements together. On success it continues with the
//! same remaining siblings as every other branch of this choice.
use super::{Group, HashMap, Test};
use std::ops::Range;

type Cursor = (usize, usize);

pub(super) struct Matrix<'a> {
    pub rows: Vec<&'a [Test]>,
    returns: Vec<Option<Cursor>>,
    forks: HashMap<Cursor, Range<usize>>,
}

impl<'a> Matrix<'a> {
    pub fn new(arms: &'a [Vec<Test>]) -> Self {
        let mut matrix = Self {
            rows: arms.iter().map(Vec::as_slice).collect(),
            returns: vec![None; arms.len()],
            forks: HashMap::new(),
        };
        let mut i = 0;
        while i < matrix.rows.len() {
            for (j, test) in matrix.rows[i].iter().enumerate() {
                let Some(choices) = &test.alternatives else {
                    continue;
                };
                let next = matrix.next(i, j + 1);
                let start = matrix.rows.len();
                for choice in choices {
                    matrix.rows.push(choice);
                    matrix.returns.push(next);
                }
                matrix.forks.insert((i, j), start..matrix.rows.len());
            }
            i += 1;
        }
        matrix
    }

    pub fn next(&self, i: usize, j: usize) -> Option<Cursor> {
        if j < self.rows[i].len() {
            Some((i, j))
        } else {
            self.returns[i]
        }
    }

    // Every branch begins with a length test. Share continuations
    // across independent columns instead of multiplying alternatives.
    pub fn expand(&self, group: Group) -> Group {
        if self.forks.is_empty() {
            return group;
        }
        let mut cursors = Vec::new();
        for cursor in group.iter() {
            if let Some(choices) = self.forks.get(cursor) {
                cursors.extend(choices.clone().map(|i| (i, 0)));
            } else {
                cursors.push(*cursor);
            }
        }
        cursors.sort_unstable();
        cursors.dedup();
        cursors.into()
    }
}
