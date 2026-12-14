//! ScriptRowPermissions.Filtered.summary_exact. Probe only keys which
//! occur on a subtraction edge. A bypass, including an invocation of a
//! shallow continuation, restores that key in the join.
use super::*;

#[derive(Clone, Default)]
pub(super) struct Closures {
    scopes: Vec<Scope>,
    bodies: HashMap<Id, (Node, Scope)>,
}

#[derive(Clone)]
struct Scope {
    first: Id,
    captures: HashMap<String, Id>,
}

impl Graph {
    pub(in super::super) fn begin_lambda(&mut self) -> bool {
        if self.computations.is_empty() {
            return false;
        }
        self.closures.scopes.push(Scope {
            first: self.ports.len(),
            captures: HashMap::new(),
        });
        true
    }

    pub(in super::super) fn mention(&mut self, name: &str, port: Id) {
        for scope in self.closures.scopes.iter_mut().rev() {
            if port >= scope.first {
                break;
            }
            if !scope.captures.contains_key(name) {
                scope.captures.insert(name.to_owned(), port);
            }
        }
    }

    pub(in super::super) fn end_lambda(&mut self, output: Id, node: &Node) {
        let scope = self.closures.scopes.pop().unwrap();
        let latent = self.ports[output].arrow.unwrap().latent;
        self.closures.bodies.insert(latent, (node.clone(), scope));
    }

    // Follow the value, not the inclusion of its effects. Only a closure
    // over this very handler's parameters has a layout known before its
    // first arm. A shadowed name cannot stand for the original register.
    pub(in super::super) fn fresh_callbacks(
        &self,
        params: &HashMap<String, Id>,
        body: &Node,
    ) -> Box<[FreshCallback]> {
        if self.closures.bodies.is_empty()
            || self.forwarded.is_empty()
            || !params.values().any(|i| self.computations.contains_key(i))
        {
            return Box::default();
        }
        let inputs: HashMap<_, _> = params
            .iter()
            .filter_map(|(name, &i)| Some((self.ports[i].arrow?.latent, name)))
            .collect();
        let mut found = Vec::new();
        for (&to, &name) in &inputs {
            visit(
                to,
                |i| {
                    if i != to && inputs.contains_key(&i) {
                        &[]
                    } else {
                        self.forwarded.get(&i).map_or(&[], Vec::as_slice)
                    }
                },
                |i| {
                    let Some((node, scope)) = self.closures.bodies.get(&i) else {
                        return;
                    };
                    if body.text_range().contains_range(node.text_range())
                        && scope.captures.iter().all(|(k, id)| {
                            params.get(k) == Some(id) && !self.computations.contains_key(id)
                        })
                    {
                        found.push(FreshCallback {
                            name: name.clone(),
                            start: node.text_range().start().into(),
                            captures: scope.captures.keys().cloned().collect(),
                        });
                    }
                },
            );
        }
        found.sort_unstable_by(|a, b| (&a.name, a.start).cmp(&(&b.name, b.start)));
        found.into()
    }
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
        if self.operations.is_empty() && self.grants.is_empty() && self.opened.is_empty() {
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
        let mut visible = HashMap::<Id, Vec<Operation>>::new();
        let mut seen = HashSet::new();
        for (start, op) in &self.operations {
            self.walk(*start, (op.parent, op.op), &mut seen, |i| {
                visible.entry(i).or_default().push(op.clone());
                false
            });
        }
        self.visible = visible;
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
            self.exits.insert(src, exits);
        }
    }

    fn walk(
        &self,
        from: Id,
        key: Key,
        seen: &mut HashSet<(Id, Key)>,
        mut hit: impl FnMut(Id) -> bool,
    ) -> bool {
        let mut work = vec![from];
        while let Some(i) = work.pop() {
            if !seen.insert((i, key)) || self.handled.get(&i).is_some_and(|xs| xs.contains(&key)) {
                continue;
            }
            if let Some(exits) = self.exits.get(&i)
                && !self.contract(i).is_some_and(|g| g.permission.allows(key.0))
            {
                work.extend_from_slice(exits);
                continue;
            }
            if hit(i) {
                return true;
            }
            work.extend_from_slice(&self.next[i]);
        }
        false
    }

    fn reaches(&self, from: Id, to: Id, key: Key) -> bool {
        self.walk(from, key, &mut HashSet::new(), |i| i == to)
    }

    pub(super) fn returned(&self, env: &project::Boundary, from: Id, to: Id) -> Atom {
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
        let plan = env.plan(self, from, to);
        Atom::Return(from, Transport::Call, removed, plan)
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
