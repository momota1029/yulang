//! Collapse inclusion cycles before reading multiple signatures from
//! a recursive component. Keep the original interface variables: two
//! distinct inputs may feed the same cycle. Visible concrete operations
//! were already filtered per site and are never merged here.
use super::*;

fn collapse(edges: &mut [Vec<Id>], seeded: &[bool]) -> Vec<Id> {
    let parts = partition(edges, std::iter::empty());
    let mut roots: Vec<_> = parts.index.iter().map(|&i| parts.members[i][0]).collect();
    let mut empty = vec![false; edges.len()];
    for members in parts.members {
        let root = members[0];
        let mut out = Vec::new();
        let mut has_input = false;
        for &i in &members {
            has_input |= seeded[i];
            for k in edges[i].drain(..) {
                if roots[k] != root && !empty[roots[k]] {
                    out.push(roots[k]);
                }
            }
        }
        out.sort_unstable();
        out.dedup();
        // Products.unseeded. Components arrive dependency-first. Skip
        // empty inputs and redirect aliases once, before reading a scheme
        // per member. Otherwise N projections on a cycle can cost N².
        if !has_input {
            match out.as_slice() {
                [] => empty[root] = true,
                &[only] => {
                    for i in members {
                        roots[i] = only;
                    }
                    continue;
                }
                _ => (),
            }
        }
        edges[root] = out;
    }
    roots
}

impl Graph {
    pub fn collapse_cycles(&mut self) {
        let mut values: Vec<_> = self
            .ports
            .iter()
            .map(|p| p.lower != Bound::default())
            .collect();
        let mut tails = vec![false; self.rows.len()];
        self.interface(self.members.iter().copied(), |i, pos| {
            if let Some(a) = self.ports[i].arrow {
                if !pos {
                    tails[a.latent] = true;
                } else if let Some(&r) = self.computations.get(&a.input) {
                    tails[r] = true;
                }
            } else if !pos {
                values[i] = true;
            }
        });
        let mut edges: Vec<_> = self
            .ports
            .iter_mut()
            .map(|p| std::mem::take(&mut p.before))
            .collect();
        self.value_roots = collapse(&mut edges, &values);
        for (i, before) in edges.into_iter().enumerate() {
            self.ports[i].before = before;
            let j = self.value_roots[i];
            self.ports[j].lower = self.ports[j].lower.join(self.ports[i].lower);
        }
        // Removing an operation can break an otherwise strongly
        // connected component. Keep the edges for the per-key probes.
        if self.calls.is_empty() && (self.grants.is_empty() || self.handled.is_empty()) {
            self.row_roots = collapse(&mut self.rows, &tails);
        }
    }

    fn row_root(&self, i: Id) -> Id {
        self.row_roots.get(i).copied().unwrap_or(i)
    }
    fn value_root(&self, i: Id) -> Id {
        self.value_roots.get(i).copied().unwrap_or(i)
    }

    pub fn generalize(&self, root: Id) -> Option<Scheme> {
        let mut env = Boundary::default();
        let mut left = TREE_LIMIT;
        env.scan(self, root, true, &mut left, 0)?;
        env.correlate(self);
        let ty = env.read(self, root, true);
        Some(Scheme { ty })
    }
}

// Only the negative leaves of the selected interface supply fresh
// constants. An internal port of a recursive peer is not an extra input.
#[derive(Default)]
pub(super) struct Boundary {
    values: HashMap<Id, Vec<Id>>,
    pub(super) tails: HashMap<Id, Vec<Id>>,
    pub(super) inputs: HashMap<Id, Vec<Id>>,
    pub(super) consumers: HashMap<Id, Id>,
    pub(super) through: HashMap<Id, Vec<Id>>,
}

impl Boundary {
    fn scan(&mut self, g: &Graph, i: Id, pos: bool, left: &mut usize, depth: usize) -> Option<()> {
        *left = left.checked_sub(1)?;
        if depth > 128 {
            return None;
        }
        if let Some(a) = g.ports[i].arrow {
            if !pos {
                self.tails
                    .entry(g.row_root(a.latent))
                    .or_default()
                    .push(a.latent);
            } else if let Some(&action) = g.computations.get(&a.input) {
                self.tails
                    .entry(g.row_root(action))
                    .or_default()
                    .push(action);
            }
            self.scan(g, a.input, !pos, left, depth + 1)?;
            self.scan(g, a.output, pos, left, depth + 1)?;
        } else if let Some(fields) = g.products.get(&i) {
            // Sharing a skeleton with the other branch of a join
            // does not itself constrain a parameter to be a product.
            if !pos && !g.required.contains_key(&i) {
                return None;
            }
            for (key, &item) in fields {
                if pos || g.requires(i, key) {
                    self.scan(g, item, pos, left, depth + 1)?;
                }
            }
        } else if !pos {
            self.values.entry(g.value_root(i)).or_default().push(i);
        }
        Some(())
    }

    fn read(&self, g: &Graph, i: Id, pos: bool) -> Ty {
        let p = &g.ports[i];
        if let Some(a) = p.arrow {
            let mut argument = None;
            let result = if pos {
                let mut atoms: Vec<_> = g.visible(a.latent).iter().cloned().map(Atom::Op).collect();
                if let Some(&action) = g.computations.get(&a.input) {
                    argument = Some(Box::new((action, g.grants[&action].clone())));
                }
                visit(
                    g.row_root(a.latent),
                    |k| &g.rows[k],
                    |k| {
                        if let Some(vars) = self.tails.get(&k) {
                            atoms.extend(vars.iter().map(|&v| g.returned(self, v, a.latent)));
                        }
                    },
                );
                atoms.sort();
                atoms.dedup();
                atoms
            } else {
                vec![Atom::Import(
                    a.latent,
                    g.grants.get(&a.latent).cloned().unwrap_or_default(),
                    self.inputs.get(&a.latent).cloned().unwrap_or_default(),
                )]
            };
            Ty::Arrow(
                Box::new(self.read(g, a.input, !pos)),
                ArrowRows { argument, result },
                Box::new(self.read(g, a.output, pos)),
            )
        } else if let Some(fields) = g.products.get(&i) {
            Ty::Product(
                fields
                    .iter()
                    .filter(|(key, _)| pos || g.requires(i, key))
                    .map(|(key, &item)| (key.clone(), self.read(g, item, pos)))
                    .collect(),
            )
        } else if pos {
            let mut vars = Vec::new();
            let mut lower = Bound::default();
            visit(
                g.value_root(i),
                |k| &g.ports[k].before,
                |k| {
                    if let Some(ids) = self.values.get(&k) {
                        vars.extend_from_slice(ids);
                    }
                    lower = lower.join(g.ports[k].lower);
                },
            );
            vars.sort();
            Ty::Output(vars, lower)
        } else {
            Ty::Input(i, p.upper)
        }
    }
}
