//! ScriptRowPermissions.Filtered.summary_exact. Probe only keys which
//! occur on a subtraction edge. A bypass, including an invocation of a
//! shallow continuation, restores that key in the join.
use super::*;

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
            self.exits.insert(src, exits);
        }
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
            if let Some(exits) = self.exits.get(&i)
                && !self.contract(i).is_some_and(|g| g.permission.allows(key.0))
            {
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
