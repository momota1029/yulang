//! ScriptRowPermissions.Filtered.summary_exact. Probe only keys which
//! occur on a subtraction edge. A bypass, including an invocation of a
//! shallow continuation, restores that key in the join.
use super::*;
use crate::recursive::branch::handlers::visibility;

#[cfg(test)]
mod observations;

#[derive(Clone, Copy)]
pub(super) struct Parameter {
    arrow: Arrow,
    direct: bool,
    // Rows are append-only. Below a callback a newly materialized
    // domain aliases another formal, not a new protection boundary.
    declared: usize,
}

#[derive(Clone)]
pub(super) struct Exit {
    targets: Vec<Id>,
    outer: Vec<Id>,
}

impl Graph {
    // CallbackState.Transfer. Only a path which forwards a function
    // value can put its code in a different parameter slot. Equal
    // permissions and equal effect rows alone imply no such path.
    pub(in super::super) fn callback_sources(
        &self,
        params: &HashMap<String, Id>,
    ) -> Box<[CallbackRoute]> {
        if params.len() < 3
            || self.forwarded.is_empty()
            || !params.values().any(|i| self.computations.contains_key(i))
        {
            return Box::default();
        }
        let functions: HashMap<_, _> = params
            .iter()
            .filter_map(|(name, &i)| Some((self.ports[i].arrow?.latent, name)))
            .collect();
        if functions.len() < 2 {
            return Box::default();
        }
        // Keep the immediate predecessors too. Jumping across a formal
        // parameter during dispatch would skip its protection boundary.
        let mut direct = HashMap::new();
        for &to in functions.keys() {
            if !self.forwarded.contains_key(&to) {
                continue;
            }
            let mut inputs = Vec::new();
            visit(
                to,
                |i| {
                    if i != to && functions.contains_key(&i) {
                        &[]
                    } else {
                        self.forwarded.get(&i).map_or(&[], Vec::as_slice)
                    }
                },
                |i| {
                    if i != to && functions.contains_key(&i) {
                        inputs.push(i);
                    }
                },
            );
            if !inputs.is_empty() {
                direct.insert(to, inputs);
            }
        }
        let mut routes = Vec::with_capacity(direct.len());
        for (&to, edges) in &direct {
            let mut sources = Vec::new();
            visit(
                to,
                |i| direct.get(&i).map_or(&[], Vec::as_slice),
                |i| {
                    if i != to {
                        sources.push(functions[&i].clone());
                    }
                },
            );
            sources.sort_unstable();
            let mut adjacent: Vec<_> = edges.iter().map(|i| functions[i].clone()).collect();
            adjacent.sort_unstable();
            routes.push(CallbackRoute {
                name: functions[&to].clone(),
                direct: adjacent,
                sources,
            });
        }
        routes.sort_unstable_by(|a, b| a.name.cmp(&b.name));
        routes.into()
    }

    pub(super) fn propagate(&mut self) {
        if self.operations.is_empty()
            && self.grants.is_empty()
            && self.opened.is_empty()
            && self.families.is_none()
        {
            return;
        }
        self.next = vec![Vec::new(); self.rows.len()];
        for (to, inputs) in self.rows.iter().enumerate() {
            for &from in inputs {
                self.next[from].push(to);
            }
        }
        for i in 0..self.members.len() {
            self.boundary(self.members[i]);
        }
        // An open default can link an input and a catch on opposite
        // sides of a cut only after substitution. Keep the enclosing
        // function's protection until the entire path reaches its exit.
        for i in 0..self.boundaries.len() {
            self.boundary(self.boundaries[i]);
        }
        if !self.parameters.is_empty() {
            let listeners: HashSet<_> = self
                .families
                .iter()
                .flat_map(|f| f.arms.iter().filter_map(|arm| arm.action))
                .collect();
            if !self.handled.is_empty() || !listeners.is_empty() {
                for i in 0..self.parameters.len() {
                    if let Parameter {
                        arrow: a,
                        direct: true,
                        ..
                    } = self.parameters[i]
                    {
                        self.parameter_boundary(a, &[], &listeners);
                    }
                }
                self.callback_boundaries(&listeners);
            }
        }
        let mut visible = if self.operations.is_empty() {
            Vec::new()
        } else {
            vec![Vec::new(); self.rows.len()]
        };
        let mut work = Vec::new();
        let mut seen = HashSet::new();
        #[cfg(test)]
        let mut order = Vec::new();
        let mut seeds = self.operations.iter();
        let mut converted = VecDeque::new();
        while let Some((start, op)) = seeds.next().or_else(|| converted.pop_front()) {
            let key = (op.parent, op.op);
            work.push(*start);
            self.traverse(
                key,
                &mut work,
                |i| {
                    let fresh = seen.insert((i, key));
                    #[cfg(test)]
                    if fresh {
                        order.push((i, key));
                    }
                    fresh
                },
                |_| false,
                |i| {
                    // Each (row, key) is visited once, even on a conversion cycle.
                    if !self.conversions.is_empty()
                        && let Some(next) = self.conversions.get(&(i, key))
                    {
                        converted.push_back(next);
                    }
                    visible[i].push(op.clone());
                    false
                },
            );
        }
        self.visible = visible;
        #[cfg(test)]
        observations::propagation(self, &order);
    }

    // Record the declared stages before substitution can turn a plain
    // result into a further arrow. In (id expose) cb the argument cb is
    // supplied to expose, after the boundary of id has already closed.
    pub(in super::super) fn instantiated(&mut self, root: Id) {
        self.register_parameters(root, false);
    }

    pub(in super::super) fn lambda_parameter(&mut self, root: Id) {
        self.register_parameters(root, true);
    }

    fn register_parameters(&mut self, mut root: Id, lambda: bool) {
        #[cfg(test)]
        let (start, n, mut visited) = (root, self.parameters.len(), Vec::new());
        while let Some(a) = self.ports[root].arrow {
            #[cfg(test)]
            visited.push(root);
            let known = self.ports[a.input].arrow.is_some();
            if (!lambda && known) || !self.computations.contains_key(&a.input) {
                self.parameters.push(Parameter {
                    arrow: a,
                    direct: lambda || !known,
                    declared: self.rows.len(),
                });
            }
            if lambda {
                break;
            }
            root = a.output;
        }
        #[cfg(test)]
        observations::ports::registration(self, start, lambda, &visited, &self.parameters[n..]);
    }

    fn value_arrows(&self, root: Id, emit: impl FnMut(Arrow)) {
        self.scan_arrows(root, true, emit);
    }

    // Products, lists and variants carry the protection of their
    // parameter. A returned arrow crosses the same boundary only
    // when called before the return. Never enter a future argument.
    fn scan_arrows(&self, root: Id, follow_return: bool, mut emit: impl FnMut(Arrow)) {
        #[cfg(test)]
        let (mut visited, mut actual) = (Vec::new(), Vec::new());
        let mut work = vec![root];
        let mut seen = HashSet::new();
        while let Some(i) = work.pop() {
            if !seen.insert(i) {
                continue;
            }
            #[cfg(test)]
            visited.push(i);
            if let Some(a) = self.ports[i].arrow {
                #[cfg(test)]
                actual.push(a);
                emit(a);
                if follow_return {
                    work.push(a.output);
                }
            } else if let Some(fields) = self.products.get(&i) {
                work.extend(fields.values().copied());
            } else if let Some(&child) = self.lists.get(&i) {
                work.push(child);
            } else if let Some((_, child)) = self.variants.get(&i) {
                work.push(*child);
            }
        }
        #[cfg(test)]
        observations::ports::arrows(self, root, follow_return, &visited, &actual);
    }

    // §10.3.4. Every pair of arrow inputs reverses the direction
    // twice. Carry each enclosing grant independently, so a shared
    // subgraph or a cycle cannot enumerate paths. An open grant still
    // needs to discover the next pair, which may itself be hidden.
    fn callback_boundaries(&mut self, listeners: &HashSet<Id>) {
        let mut work = Vec::new();
        for &Parameter {
            arrow: a, declared, ..
        } in &self.parameters
        {
            // Determine *which* functions arrive only once the shapes
            // have settled. For a polymorphic identity the entire input
            // may instead be forwarded out again without being called.
            if self.leaf(a.input) {
                continue;
            }
            let mut returned = HashSet::new();
            if !self.leaf(a.output) {
                self.value_arrows(a.output, |r| {
                    returned.insert(r.latent);
                });
            }
            self.scan_arrows(a.input, false, |q| {
                if returned.is_empty() || self.called_before_return(q.latent, &returned) {
                    work.push((q.latent, q, a.output, declared));
                }
            });
        }
        let mut seen = HashSet::new();
        let mut cuts = Vec::<(Arrow, Vec<Id>)>::new();
        let mut indices = HashMap::new();
        while let Some((owner, q, result, declared)) = work.pop() {
            if !seen.insert((owner, q.input, q.output, q.latent, result, declared)) {
                continue;
            }
            let mut results = HashSet::new();
            if !self.leaf(q.output) {
                let mut returned = HashSet::new();
                self.value_arrows(result, |r| {
                    returned.insert(r.latent);
                });
                self.value_arrows(q.output, |r| {
                    results.insert(r.latent);
                    if self.called_before_return(r.latent, &returned) {
                        work.push((owner, r, result, declared));
                    }
                });
            }
            if self.leaf(q.input) {
                continue;
            }
            self.value_arrows(q.input, |f| {
                if self.leaf(f.input)
                    || (!results.is_empty() && !self.called_before_return(f.latent, &results))
                {
                    return;
                }
                if !self
                    .contract(owner)
                    .is_some_and(|g| g.permission == Permission::Glob)
                {
                    let index =
                        *indices
                            .entry((f.input, f.output, f.latent))
                            .or_insert_with(|| {
                                cuts.push((f, Vec::new()));
                                cuts.len() - 1
                            });
                    cuts[index].1.push(owner);
                }
                self.value_arrows(f.input, |x| {
                    work.push((owner, x, f.output, declared));
                    if x.latent < declared {
                        work.push((x.latent, x, f.output, declared));
                    }
                });
            });
        }
        for (f, mut grants) in cuts {
            grants.sort_unstable();
            grants.dedup();
            self.parameter_boundary(f, &grants, listeners);
        }
    }

    // Forwarding f back through the result cancels the crossing before
    // a later application supplies its argument. A separate call inside
    // q still crosses it, even if the same f also comes back as a value.
    fn called_before_return(&self, start: Id, results: &HashSet<Id>) -> bool {
        #[cfg(test)]
        let mut order = Vec::new();
        let mut work = vec![start];
        let mut seen = HashSet::new();
        while let Some(i) = work.pop() {
            if results.contains(&i) || !seen.insert(i) {
                continue;
            }
            #[cfg(test)]
            order.push(i);
            for &to in &self.next[i] {
                if !self
                    .forwarded
                    .get(&to)
                    .is_some_and(|sources| sources.contains(&i))
                {
                    #[cfg(test)]
                    observations::called(self, start, results, &order, true);
                    return true;
                }
                work.push(to);
            }
        }
        #[cfg(test)]
        observations::called(self, start, results, &order, false);
        false
    }

    fn parameter_boundary(&mut self, a: Arrow, outer: &[Id], listeners: &HashSet<Id>) {
        if self.leaf(a.input) {
            return;
        }
        let mut inputs = Vec::new();
        self.value_arrows(a.input, |f| inputs.push(f.latent));
        if inputs.is_empty() {
            return;
        }
        let mut outputs = vec![a.latent];
        self.value_arrows(a.output, |f| outputs.push(f.latent));
        outputs.extend_from_slice(&self.pure_rows);
        for src in inputs {
            // Stop at the first exit. An identity (including a weak
            // alias of a handler) can even share its input and output
            // row. Such a path has no local catch to bypass.
            #[cfg(test)]
            let mut order = Vec::new();
            let mut exits = Vec::new();
            let mut observes = false;
            visit(
                src,
                |i| {
                    if outputs.contains(&i) {
                        &[]
                    } else {
                        &self.next[i]
                    }
                },
                |i| {
                    #[cfg(test)]
                    order.push(i);
                    if outputs.contains(&i) {
                        exits.push(i);
                    } else {
                        observes |= self.handled.contains_key(&i) || listeners.contains(&i);
                    }
                },
            );
            #[cfg(test)]
            observations::cut(
                self,
                src,
                &outputs,
                Some((listeners, outer)),
                &order,
                &exits,
                observes,
            );
            if observes {
                self.exits.insert(
                    src,
                    Exit {
                        targets: exits,
                        outer: outer.to_vec(),
                    },
                );
            }
        }
    }

    // A function in the current SCC has no solved signature to open
    // yet. Find its unfiltered input-to-output dependencies, so that a
    // denied incoming occurrence can cross the body without becoming
    // visible to its handlers (Filtered.nested_forward).
    fn boundary(&mut self, root: Id) {
        let mut inputs = Vec::new();
        let mut outputs = Vec::new();
        #[cfg(test)]
        let mut visited = Vec::new();
        self.interface([root], |i, pos| {
            #[cfg(test)]
            visited.push((i, pos));
            if let Some(a) = self.ports[i].arrow {
                if pos {
                    outputs.push(a.latent);
                    if let Some(&action) = self.computations.get(&a.input) {
                        inputs.extend_from_slice(self.paths(&action));
                    }
                } else if !self.rows[a.latent].is_empty() {
                    inputs.push(a.latent);
                }
            }
        });

        // A pure callback demand also observes protected occurrences.
        outputs.extend_from_slice(&self.pure_rows);
        #[cfg(test)]
        observations::ports::interface(self, root, &visited, &inputs, &outputs);
        for src in inputs {
            #[cfg(test)]
            let mut order = Vec::new();
            let mut exits = Vec::new();
            visit(
                src,
                |i| &self.next[i],
                |i| {
                    #[cfg(test)]
                    order.push(i);
                    if outputs.contains(&i) {
                        exits.push(i);
                    }
                },
            );
            #[cfg(test)]
            observations::cut(self, src, &outputs, None, &order, &exits, true);
            self.exits.insert(
                src,
                Exit {
                    targets: exits,
                    outer: Vec::new(),
                },
            );
        }
    }

    pub(super) fn protected_exits(&self, i: Id, key: Key) -> Option<&[Id]> {
        let exit = self.exits.get(&i)?;
        let allows = |g: &Grant| g.permission.allows(key.0);
        // A domain materialized by substitution is an alias. Its
        // concrete callee's contract is checked on the opened scheme.
        // A direct parameter with no contract is hidden by default.
        let inner = self.contract(i).map_or(!exit.outer.is_empty(), allows);
        visibility::bypass(inner, || {
            exit.outer
                .iter()
                .all(|&id| self.contract(id).is_some_and(allows))
        })
        .then_some(&exit.targets)
    }

    pub(super) fn walk(
        &self,
        from: Id,
        key: Key,
        seen: &mut HashSet<(Id, Key)>,
        hit: impl FnMut(Id) -> bool,
    ) -> bool {
        self.filtered(from, key, seen, |_| false, hit)
    }

    pub(super) fn filtered(
        &self,
        from: Id,
        key: Key,
        seen: &mut HashSet<(Id, Key)>,
        skip: impl Fn(Id) -> bool,
        hit: impl FnMut(Id) -> bool,
    ) -> bool {
        self.traverse(key, &mut vec![from], |i| seen.insert((i, key)), skip, hit)
    }

    // A fixed operation needs only a row stamp. For propagation with
    // conversions, callers instead mark the full (row, operation) pair.
    pub(super) fn traverse(
        &self,
        key: Key,
        work: &mut Vec<Id>,
        mut first: impl FnMut(Id) -> bool,
        skip: impl Fn(Id) -> bool,
        mut hit: impl FnMut(Id) -> bool,
    ) -> bool {
        while let Some(i) = work.pop() {
            if !first(i) || self.handled.get(&i).is_some_and(|xs| xs.contains(&key)) || skip(i) {
                continue;
            }
            if let Some(exits) = self.protected_exits(i, key) {
                work.extend_from_slice(exits);
                continue;
            }
            if hit(i) {
                work.clear();
                return true;
            }
            work.extend_from_slice(&self.next[i]);
        }
        false
    }

    fn reaches(&self, from: Id, to: Id, key: Key) -> bool {
        self.walk(from, key, &mut HashSet::new(), |i| i == to)
    }

    pub(super) fn returned(
        &self,
        from: Id,
        to: Id,
        plan: impl FnOnce() -> Option<Box<Plan>>,
    ) -> Atom {
        // The two paths can coexist. A forwarded path bypasses every
        // catch, so the upper bound absorbs the released path (§7.3).
        if from == to || self.forwarded.contains_key(&to) {
            let mut kept = false;
            visit(
                to,
                |i| self.forwarded.get(&i).map_or(&[], Vec::as_slice),
                |i| kept |= i == from,
            );
            if kept {
                return Atom::Return(from, Transport::Forward, vec![], None);
            }
        }
        let mut removed = Vec::new();
        if let Some(grant) = self.contract(from) {
            removed.extend(
                self.handled
                    .values()
                    .flatten()
                    .copied()
                    .filter(|k| grant.permission.allows(k.0)),
            );
            removed.sort_unstable();
            removed.dedup();
            removed.retain(|&k| !self.reaches(from, to, k));
        }
        Atom::Return(from, Transport::Call, removed, plan())
    }

    // Named permissions contribute evidence to T3 and method lookup,
    // never an obligation to emit the operation. A glob names no parent.
    pub fn known(&self, to: Id, catalog: &effects::Catalog) -> Vec<u64> {
        let mut parents: Vec<_> = self.visible(to).iter().map(|x| x.parent).collect();
        for (&from, grant) in &self.grants {
            if let Permission::Only(ids) = &grant.permission {
                for &p in ids {
                    if !parents.contains(&p)
                        && catalog.keys(p).any(|key| self.reaches(from, to, key))
                    {
                        parents.push(p);
                    }
                }
            }
        }
        parents
    }
}
