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
        for &target in self.product_bounds.keys() {
            values[target] = true;
        }
        for &(_, item) in &self.folds {
            values[item] = true;
        }
        for &(_, result, op) in &self.operators {
            if op == Arithmetic::Div {
                values[result] = true;
            }
        }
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
        for &id in self.shared.values.values() {
            values[id] = true;
        }
        for &id in self.shared.tails.values() {
            tails[id] = true;
        }
        let mut edges: Vec<_> = self
            .ports
            .iter_mut()
            .map(|p| std::mem::take(&mut p.before))
            .collect();
        self.value_roots = collapse(&mut edges, &values);
        // Index the structured lower bounds once for the whole SCC.
        for (target, sources) in std::mem::take(&mut self.product_bounds) {
            self.product_bounds
                .entry(self.value_roots[target])
                .or_default()
                .extend(sources);
        }
        for (i, before) in edges.into_iter().enumerate() {
            self.ports[i].before = before;
            let j = self.value_roots[i];
            self.ports[j].lower = self.ports[j].lower.join(self.ports[i].lower);
        }
        // Removing an operation can break an otherwise strongly
        // connected component. Keep the edges for the per-key probes.
        if self.calls.is_empty()
            && (self.grants.is_empty() && self.opened.is_empty() || self.handled.is_empty())
        {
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
        let mut env = Boundary::new(self, root);
        let mut left = TREE_LIMIT;
        env.scan(self, root, true, &mut left, 0)?;
        let folds = env.folds(self)?;
        let arithmetic = env.arithmetic(self)?;
        env.correlate(self);
        let ty = env.read(self, root, true);
        let template = match &self.template {
            None => None,
            Some(g) => Some(Box::new(g.read_defaults(root)?)),
        };
        let captures = if self.shared.is_empty() {
            None
        } else {
            let mut values = Vec::new();
            for (&slot, &id) in &self.shared.values {
                // Every list occurrence in this component refers to
                // the same invariant center. Carry its type and cap in
                // the capture even if only the result mentions it.
                if !self.leaf(id) {
                    let center = *self.lists.get(&id)?;
                    if !self.leaf(center) {
                        return None;
                    }
                }
                let mut input = env.read(self, id, true);
                if let Ty::Output(sources, _) = &mut input {
                    sources.retain(|&v| v != id);
                }
                values.push((slot, id, input, self.ports[id].upper));
            }
            let tails = self
                .shared
                .tails
                .iter()
                .map(|(&slot, &id)| {
                    let mut atoms = env.row(self, id);
                    atoms.retain(|a| !matches!(a,Atom::Return(i,..) if *i == id));
                    (slot, id, self.contract(id).cloned(), atoms)
                })
                .collect();
            Some(Box::new(stored::Captures { values, tails }))
        };
        Some(Scheme {
            stored: None,
            captures,
            #[cfg(test)]
            collector_report: self.collector_report(root, &ty, &folds),
            #[cfg(test)]
            guard_report: self.guard_report(root, &ty),
            #[cfg(test)]
            fold_report: self.fold_report(root, &folds),
            #[cfg(test)]
            loop_report: self.loop_report(root, &ty, &folds),
            #[cfg(test)]
            state_report: self.state_report(root, &ty),
            #[cfg(test)]
            arithmetic_report: self.arithmetic_report(root, &ty, &arithmetic),
            ty,
            folds,
            arithmetic: super::operators::ordered(arithmetic)?,
            has_origins: !env.origins.is_empty(),
            template,
        })
    }

    fn read_defaults(&self, root: Id) -> Option<Template> {
        let mut env = Boundary::new(self, root);
        let mut left = TREE_LIMIT;
        env.scan(self, root, true, &mut left, 0)?;
        for default in &self.defaults {
            env.scan(self, default.from, true, &mut left, 0)?;
            env.scan(self, default.to, false, &mut left, 0)?;
        }
        env.folds(self)?;
        env.arithmetic(self)?;
        env.correlate(self);
        Some(Template {
            body: env.read(self, root, true),
            defaults: self
                .defaults
                .iter()
                .map(|d| Choice {
                    thunk: d.thunk,
                    // Other SCC members are internal to this signature.
                    // Only this root's negative inputs are substituted.
                    missing: d.missing.as_ref().map(|keys| {
                        keys.iter()
                            .filter(|(id, _)| env.records.contains(id))
                            .cloned()
                            .collect()
                    }),
                    from: env.read(self, d.from, true),
                    to: env.read(self, d.to, false),
                })
                .collect(),
        })
    }
}

// Only the negative leaves of the selected interface supply fresh
// constants. An internal port of a recursive peer is not an extra input.
#[derive(Default)]
pub(super) struct Boundary {
    records: HashSet<Id>,
    origins: HashMap<Id, Vec<Id>>,
    alternatives: HashMap<Id, Vec<Id>>,
    values: HashMap<Id, Vec<Id>>,
    pub(super) tails: HashMap<Id, Vec<Id>>,
    pub(super) inputs: HashMap<Id, Vec<Id>>,
    pub(super) consumers: HashMap<Id, Id>,
    pub(super) through: HashMap<Id, Vec<Id>>,
}

impl Boundary {
    fn arithmetic(&mut self, g: &Graph) -> Option<Vec<Requirement>> {
        for &(_, result, op) in &g.operators {
            if op == Arithmetic::Div {
                self.values
                    .entry(g.value_root(result))
                    .or_default()
                    .push(result);
            }
        }
        g.operators
            .iter()
            .map(|&(carrier, result, op)| {
                let Ty::Output(inputs, lower) = self.read(g, carrier, true) else {
                    return None;
                };
                if inputs.is_empty()
                    || lower != Bound::default()
                    || (op == Arithmetic::Div && inputs.contains(&result))
                {
                    return None;
                }
                Some(Requirement {
                    op,
                    inputs,
                    output: (op == Arithmetic::Div).then_some((result, g.ports[result].upper)),
                })
            })
            .collect()
    }

    // Include each associated item before examining any receiver.
    // Otherwise a union can silently lose an input that comes from a
    // later demand, depending on the order of applications.
    fn folds(&mut self, g: &Graph) -> Option<Vec<Fold>> {
        if g.folds.is_empty() {
            return Some(Vec::new());
        }
        for &(_, item) in &g.folds {
            if !g.leaf(item) {
                return None;
            }
            self.values
                .entry(g.value_root(item))
                .or_default()
                .push(item);
        }
        let mut demands = Vec::with_capacity(g.folds.len());
        for &(source, item) in &g.folds {
            let Ty::Output(inputs, lower) = self.read(g, source, true) else {
                return None;
            };
            if inputs.is_empty() || lower != Bound::default() {
                return None;
            }
            demands.push(Fold {
                inputs,
                item,
                upper: g.ports[item].upper,
            });
        }
        super::folds::group(demands, &mut self.values)
    }

    fn new(g: &Graph, root: Id) -> Self {
        let mut env = Self::default();
        for &id in g.shared.values.values() {
            env.values.entry(g.value_root(id)).or_default().push(id);
        }
        for &id in g.shared.tails.values() {
            env.tails.entry(g.row_root(id)).or_default().push(id);
        }
        if !g.products.is_empty() {
            g.interface([root], |id, pos| {
                if !pos && g.products.contains_key(&id) {
                    env.records.insert(id);
                }
            });
        }
        env
    }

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
        } else if let Some((_, item)) = g.variants.get(&i) {
            if !pos && !g.enum_sites.contains_key(&i) {
                return None;
            }
            self.scan(g, *item, pos, left, depth + 1)?;
        } else if let Some(&item) = g.lists.get(&i) {
            // A fixed element type contributes its lower bound, never
            // a free parameter in the result of concatenation.
            if pos || g.ports[item].upper != Some(g.ports[item].lower) {
                self.scan(g, item, pos, left, depth + 1)?;
            }
        } else if let Some(fields) = g.products.get(&i) {
            // Sharing a skeleton with the other branch of a join
            // does not itself constrain a parameter to be a product.
            if !pos && !g.required.contains_key(&i) {
                return None;
            }
            if pos && !product::tuple(fields) && !g.provided.contains(&i) {
                // Width forgets non-common keys. Keep the actual sources
                // internally: a later default distinguishes absence from
                // a present field that was omitted from the public type.
                let mut origins = Vec::new();
                visit(
                    i,
                    |j| g.product_inputs.get(&j).map_or(&[], Vec::as_slice),
                    |j| {
                        if g.provided.contains(&j) || self.records.contains(&j) {
                            origins.push(j);
                        }
                    },
                );
                if origins.len() > 1
                    || origins
                        .first()
                        .is_some_and(|j| self.records.contains(j) || g.spreads.contains_key(j))
                {
                    for &j in &origins {
                        if g.provided.contains(&j) {
                            self.scan(g, j, true, left, depth + 1)?;
                        }
                    }
                    self.origins.insert(i, origins);
                }
            }
            if pos && let Some(spread) = g.spreads.get(&i) {
                self.scan(g, spread.tail, true, left, depth + 1)?;
            }
            for (key, &item) in fields {
                if pos || g.exposes(i, key) {
                    self.scan(g, item, pos, left, depth + 1)?;
                }
            }
        } else if !pos {
            if !g.ports[i].annotated {
                self.values.entry(g.value_root(i)).or_default().push(i);
            }
        } else if !g.product_bounds.is_empty() {
            let mut products = Vec::new();
            visit(
                g.value_root(i),
                |k| &g.ports[k].before,
                |k| {
                    if let Some(ids) = g.product_bounds.get(&k) {
                        products.extend_from_slice(ids);
                    }
                },
            );
            if !products.is_empty() {
                products.sort_unstable();
                products.dedup();
                for &id in &products {
                    self.scan(g, id, true, left, depth + 1)?;
                }
                self.alternatives.insert(i, products);
            }
        }
        Some(())
    }

    fn row(&self, g: &Graph, row: Id) -> Vec<Atom> {
        let mut atoms: Vec<_> = g.visible(row).iter().cloned().map(Atom::Op).collect();
        visit(
            g.row_root(row),
            |k| &g.rows[k],
            |k| {
                if let Some(vars) = self.tails.get(&k) {
                    atoms.extend(vars.iter().map(|&v| g.returned(self, v, row)));
                }
            },
        );
        atoms.sort();
        atoms.dedup();
        atoms
    }

    fn read(&self, g: &Graph, i: Id, pos: bool) -> Ty {
        let p = &g.ports[i];
        if let Some(a) = p.arrow {
            let mut argument = None;
            let result = if pos {
                if let Some(&action) = g.computations.get(&a.input) {
                    argument = Some(Box::new((action, g.action_grant(action))));
                }
                self.row(g, a.latent)
            } else {
                vec![Atom::Import(
                    a.latent,
                    g.contract(a.latent).cloned().unwrap_or_default(),
                    self.inputs.get(&a.latent).cloned().unwrap_or_default(),
                )]
            };
            Ty::Arrow(
                Box::new(self.read(g, a.input, !pos)),
                ArrowRows { argument, result },
                Box::new(self.read(g, a.output, pos)),
            )
        } else if let Some((head, item)) = g.variants.get(&i) {
            Ty::Enum(head.clone(), Box::new(self.read(g, *item, pos)))
        } else if let Some(&center) = g.lists.get(&i) {
            let upper = g.ports[center].upper;
            let mut item = self.read(g, center, true);
            if let Ty::Output(vars, lower) = &mut item {
                if upper == Some(*lower) {
                    vars.clear();
                } else if vars.is_empty() && *lower == Bound::default() {
                    // Even with no elements, [] has a fresh parameter
                    // at every use of the generalized function.
                    vars.push(center);
                }
            }
            Ty::List(center, Box::new(item), upper)
        } else if let Some(fields) = g.products.get(&i) {
            Ty::Product(
                fields
                    .iter()
                    .filter(|(key, _)| pos || g.exposes(i, key))
                    .map(|(key, &item)| (key.clone(), self.read(g, item, pos)))
                    .collect(),
                Box::new(Layout {
                    id: i,
                    open: g.open_records.contains(&i),
                    spread: g.spreads.get(&i).filter(|_| pos).map(|s| {
                        Box::new(product::Spread {
                            tail: self.read(g, s.tail, true),
                            fixed: s.fixed.clone(),
                        })
                    }),
                    sources: self
                        .origins
                        .get(&i)
                        .into_iter()
                        .flatten()
                        .map(|&j| {
                            if g.provided.contains(&j) {
                                defaults::Origin::Literal(self.read(g, j, true))
                            } else {
                                defaults::Origin::Parameter(j)
                            }
                        })
                        .collect(),
                    optional: g.optional.get(&i).cloned().unwrap_or_default(),
                    auto: !pos && g.accepts_empty(i) == Some(true),
                }),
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
            vars.dedup();
            if let Some(ids) = self.alternatives.get(&i) {
                let mut parts = Vec::with_capacity(ids.len() + 1);
                if !vars.is_empty() || lower != Bound::default() {
                    parts.push(Ty::Output(vars, lower));
                }
                parts.extend(ids.iter().map(|&id| self.read(g, id, true)));
                Ty::Union(parts)
            } else {
                Ty::Output(vars, lower)
            }
        } else {
            Ty::Input(i, p.upper)
        }
    }
}
