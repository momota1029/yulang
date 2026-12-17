//! ScriptRowPermissions.Filtered.summary_exact. Probe only keys which
//! occur on a subtraction edge. A bypass, including an invocation of a
//! shallow continuation, restores that key in the join.
use super::*;
use crate::recursive::branch::handlers::visibility;

#[derive(Clone, Copy)]
pub(super) enum Parameter {
    Direct(Arrow),
    Callback(Arrow),
}

#[derive(Clone)]
pub(super) struct Exit {
    targets: Vec<Id>,
    outer: Option<Id>,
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
                    match self.parameters[i] {
                        Parameter::Direct(a) => self.parameter_boundary(a, None, &listeners),
                        Parameter::Callback(q) => self.callback_boundary(q, &listeners),
                    }
                }
            }
        }
        let mut visible = if self.operations.is_empty() {
            Vec::new()
        } else {
            vec![Vec::new(); self.rows.len()]
        };
        let mut work = Vec::new();
        let mut seen = HashSet::new();
        let mut seeds = self.operations.iter();
        let mut converted = VecDeque::new();
        while let Some((start, op)) = seeds.next().or_else(|| converted.pop_front()) {
            let key = (op.parent, op.op);
            work.push(*start);
            self.traverse(
                key,
                &mut work,
                |i| seen.insert((i, key)),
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
    }

    // Record the declared stages before substitution can turn a plain
    // result into a further arrow. In (id expose) cb the argument cb is
    // supplied to expose, after the boundary of id has already closed.
    pub(in super::super) fn instantiated(&mut self, mut root: Id) {
        while let Some(a) = self.ports[root].arrow {
            if let Some(q) = self.ports[a.input].arrow {
                if !self
                    .contract(q.latent)
                    .is_some_and(|g| g.permission == Permission::Glob)
                {
                    self.parameters.push(Parameter::Callback(q));
                }
            } else if !self.computations.contains_key(&a.input) {
                self.parameters.push(Parameter::Direct(a));
            }
            root = a.output;
        }
    }

    // A lambda has no previously solved scheme. Its body may have
    // forced a parameter to be a function already.
    pub(in super::super) fn lambda_parameter(&mut self, root: Id) {
        if let Some(a) = self.ports[root].arrow
            && !self.computations.contains_key(&a.input)
        {
            self.parameters.push(Parameter::Direct(a));
        }
    }

    // Follow values carried by an argument or a result, never the
    // future arguments of a callback stored inside that value.
    fn value_arrows(&self, root: Id, mut emit: impl FnMut(Arrow)) {
        let mut work = vec![root];
        let mut seen = HashSet::new();
        while let Some(i) = work.pop() {
            if !seen.insert(i) {
                continue;
            }
            if let Some(a) = self.ports[i].arrow {
                emit(a);
                work.push(a.output);
            } else if let Some(fields) = self.products.get(&i) {
                work.extend(fields.values().copied());
            } else if let Some(&child) = self.lists.get(&i) {
                work.push(child);
            } else if let Some((_, child)) = self.variants.get(&i) {
                work.push(*child);
            }
        }
    }

    // §10.3.4. In q f, f crosses q's boundary in reverse. When q
    // calls f with a callback, the second reversal protects that
    // callback inside f. The matching release is at f's result.
    fn callback_boundary(&mut self, q: Arrow, listeners: &HashSet<Id>) {
        // In apply q f = q f, only substitution tells us whether f
        // accepts a callback. Inspect its domain after shape solving.
        if self.leaf(q.input) {
            return;
        }
        let mut arguments = Vec::new();
        self.value_arrows(q.input, |f| {
            if !self.leaf(f.input) {
                arguments.push(f);
            }
        });
        if arguments.is_empty() {
            return;
        }
        let mut results = HashSet::new();
        if !self.leaf(q.output) {
            self.value_arrows(q.output, |result| {
                results.insert(result.latent);
            });
        }
        for f in arguments {
            if results.is_empty() || self.called_before_return(f.latent, &results) {
                self.parameter_boundary(f, Some(q.latent), listeners);
            }
        }
    }

    // Forwarding f back through the result cancels the crossing before
    // a later application supplies its argument. A separate call inside
    // q still crosses it, even if the same f also comes back as a value.
    fn called_before_return(&self, start: Id, results: &HashSet<Id>) -> bool {
        let mut work = vec![start];
        let mut seen = HashSet::new();
        while let Some(i) = work.pop() {
            if results.contains(&i) || !seen.insert(i) {
                continue;
            }
            for &to in &self.next[i] {
                if !self
                    .forwarded
                    .get(&to)
                    .is_some_and(|sources| sources.contains(&i))
                {
                    return true;
                }
                work.push(to);
            }
        }
        false
    }

    fn parameter_boundary(&mut self, a: Arrow, outer: Option<Id>, listeners: &HashSet<Id>) {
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
                    if outputs.contains(&i) {
                        exits.push(i);
                    } else {
                        observes |= self.handled.contains_key(&i) || listeners.contains(&i);
                    }
                },
            );
            if observes {
                self.exits.insert(
                    src,
                    Exit {
                        targets: exits,
                        outer,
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
        self.interface([root], |i, pos| {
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
        for src in inputs {
            let mut exits = Vec::new();
            visit(
                src,
                |i| &self.next[i],
                |i| {
                    if outputs.contains(&i) {
                        exits.push(i);
                    }
                },
            );
            self.exits.insert(
                src,
                Exit {
                    targets: exits,
                    outer: None,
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
        let inner = self.contract(i).map_or(exit.outer.is_some(), allows);
        visibility::bypass(inner, || {
            exit.outer
                .is_none_or(|id| self.contract(id).is_some_and(allows))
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
