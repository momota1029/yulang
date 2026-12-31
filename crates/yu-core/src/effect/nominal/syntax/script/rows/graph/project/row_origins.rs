//! EffectProjection. Store nonempty tail buckets on the fixed inclusion
//! graph. Forwarding, subtraction and concrete effects use original IDs.
use super::*;

impl Boundary {
    pub(super) fn direct_row(&self, g: &Graph, row: Id) -> Option<Vec<Atom>> {
        let ops = g.visible(row);
        let conditional = !self.consumers.is_empty();
        if conditional && !ops.is_empty() {
            return None;
        }
        let mut ids = Vec::new();
        if !self.tails.is_empty() {
            let root = g.row_root(row);
            if conditional && self.tails.contains_key(&root) {
                return None;
            }
            if g.rows[root].is_empty() {
                if let Some(xs) = self.tails.get(&root) {
                    ids.extend_from_slice(xs);
                }
            } else {
                let mut reads = self.tail_reads.borrow_mut();
                if !std::mem::replace(&mut reads.walked, true) && !conditional {
                    // A single wide row needs neither a summary per point
                    // nor a dense table for callback plans.
                    visit(
                        root,
                        |i| &g.rows[i],
                        |i| {
                            if let Some(xs) = self.tails.get(&i) {
                                ids.extend_from_slice(xs);
                            }
                        },
                    );
                } else {
                    let pool = reads.shared.get_or_insert_default();
                    let term = pool.read(g, self, root);
                    if conditional && term != Term::Empty {
                        return None;
                    }
                    pool.collect(self, term, &mut ids);
                }
            }
        }
        // Reader.silent: a consumer cannot produce an atom on its own.
        if ids.is_empty() && ops.is_empty() {
            return Some(Vec::new());
        }
        debug_assert!(!conditional);
        ids.sort_unstable();
        ids.dedup();
        let mut atoms = Vec::with_capacity(ops.len() + ids.len());
        atoms.extend(ops.iter().cloned().map(|op| Atom::Op(op, None)));
        for from in ids {
            atoms.push(g.returned(
                from,
                row,
                || None,
                #[cfg(test)]
                &mut Default::default(),
            ));
        }
        atoms.sort();
        atoms.dedup();
        Some(atoms)
    }

    // Supports.register. A repeated registration, even a new original
    // ID at a collapsed row, changes only what expanding its bucket reads.
    pub(super) fn add_tail(&mut self, g: &Graph, id: Id) {
        let root = g.row_root(id);
        let ids = self.tails.entry(root).or_default();
        if ids.is_empty() {
            let reads = self.tail_reads.get_mut();
            if reads
                .shared
                .as_ref()
                .is_some_and(|p| p.cones.contains(root))
            {
                *reads = Reads::default();
            }
        }
        ids.push(id);
    }
}

#[derive(Default)]
pub(super) struct Reads {
    walked: bool,
    shared: Option<Box<Pool>>,
}

#[derive(Default)]
struct Pool {
    cones: Cones<Term>,
    pairs: Vec<(Term, Term)>,
}

#[derive(Default, Clone, Copy, PartialEq, Eq)]
enum Term {
    #[default]
    Empty,
    Bucket(Id),
    Pair(usize),
}

impl Pool {
    // A component owns one handle, never one copy of its full set
    // per vertex. Allocate at most one pair per merge.
    fn read(&mut self, g: &Graph, env: &Boundary, root: Id) -> Term {
        self.cones.read(
            root,
            |i| &g.rows[i],
            |i| {
                if env.tails.contains_key(&i) {
                    Term::Bucket(i)
                } else {
                    Term::Empty
                }
            },
            |a, b| {
                *a = match (*a, b) {
                    (Term::Empty, x) | (x, Term::Empty) => x,
                    (x, y) if x == y => x,
                    pair => {
                        let i = self.pairs.len();
                        self.pairs.push(pair);
                        Term::Pair(i)
                    }
                };
            },
        )
    }

    fn collect(&self, env: &Boundary, term: Term, ids: &mut Vec<Id>) {
        let mut seen = VisitMarks::default();
        let mut emitted = VisitMarks::default();
        let mut stack = smallvec::SmallVec::<[Term; 4]>::new();
        stack.push(term);
        while let Some(t) = stack.pop() {
            match t {
                Term::Bucket(i) if emitted.insert(i) => ids.extend_from_slice(&env.tails[&i]),
                Term::Pair(i) if seen.insert(i) => {
                    let (x, y) = self.pairs[i];
                    stack.extend([x, y]);
                }
                _ => {}
            }
        }
    }
}

#[cfg(test)]
mod tests;
