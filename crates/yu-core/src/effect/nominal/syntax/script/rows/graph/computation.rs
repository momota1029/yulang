//! §5.5c, §7.3. Calls have two independent sources of effects. The
//! callee's own row is never filtered by its treatment of the argument.
use super::*;
use project::Boundary;

impl Graph {
    // Reopening an arrow preserves its argument contract even inside
    // a record origin or a default template. Only local grants are
    // evidence for method lookup (Graph::known).
    pub(super) fn contract(&self, row: Id) -> Option<&Grant> {
        self.grants.get(&row).or_else(|| self.opened.get(&row))
    }

    pub(super) fn action_grant(&self, row: Id) -> Grant {
        self.contract(row)
            .expect("a computation row is declared, forwarded or reopened")
            .clone()
    }

    pub(in super::super) fn paths<'a>(&'a self, action: &'a Id) -> &'a [Id] {
        self.alternatives
            .get(action)
            .map_or(std::slice::from_ref(action), Vec::as_slice)
    }

    pub(in super::super) fn add_action(&mut self, input: Id, path: Id) {
        let Some(&old) = self.computations.get(&input) else {
            self.computations.insert(input, path);
            return;
        };
        if old == path {
            return;
        }
        if let Some(paths) = self.alternatives.get_mut(&old) {
            paths.push(path);
            self.include(old, path);
        } else {
            let row = self.row();
            self.include(row, old);
            self.include(row, path);
            self.computations.insert(input, row);
            self.alternatives.insert(row, vec![old, path]);
        }
    }

    // A partial application can return an arrow before its computation
    // argument is supplied. Follow the solved value-flow edges, including
    // aliases, and route the remaining argument contravariantly.
    pub(super) fn forward_arguments(&mut self) {
        if self.computations.is_empty() || self.forwarded.is_empty() {
            return;
        }
        let mut actions = HashMap::new();
        let mut pending = Vec::new();
        for a in self.ports.iter().filter_map(|p| p.arrow) {
            if let Some(&r) = self.computations.get(&a.input) {
                actions.insert(a.latent, r);
            } else if self.forwarded.contains_key(&a.latent) {
                pending.push(a);
            }
        }
        for a in pending {
            let origins = self.origins(a.latent);
            let mut strict = false;
            let mut paths = Vec::new();
            for i in origins {
                if let Some(action) = actions.get(&i) {
                    paths.extend_from_slice(self.paths(action));
                } else {
                    strict = true;
                }
            }
            if paths.is_empty() {
                continue;
            }
            // §5.5c. A strict target executes the whole argument at this
            // stage. Keep its bypass alongside the handler contracts so
            // that a later call can still defer the computation.
            if strict {
                let input = self.row();
                self.grants.insert(input, Grant::default());
                self.add_action(a.input, input);
                self.include(input, a.latent);
            }
            paths.sort_unstable();
            paths.dedup();
            for path in paths {
                let grant = self.action_grant(path);
                let input = self.row();
                self.grants.insert(input, grant);
                self.forwarded_slot(input);
                self.add_action(a.input, input);
                self.include(input, path);
            }
            actions.insert(a.latent, self.computations[&a.input]);
        }
        // A call through an alias was recorded before shape solving.
        // Its argument now belongs to the formal, not to a strict bypass.
        self.calls.retain(|&site, (receiver, mask)| {
            if let Some(&action) = actions.get(receiver)
                && *mask == Permission::Glob
            {
                let inputs = std::mem::take(&mut self.rows[site]);
                self.rows[action].extend(inputs);
                return false;
            }
            true
        });
    }

    fn origins(&self, receiver: Id) -> Vec<Id> {
        let mut out = Vec::new();
        visit(
            receiver,
            |i| self.forwarded.get(&i).map_or(&[], Vec::as_slice),
            |i| {
                if !self.forwarded.contains_key(&i) {
                    out.push(i);
                }
            },
        );
        out
    }

    // A handler can remove a key only if no continuation returns it.
    // A branch that can call an ordinary function forwards the argument.
    pub(super) fn resolve_consumers(&mut self) {
        if self.handlers.is_empty() {
            return;
        }
        for (&site, (receiver, mask)) in &self.calls {
            let mut common: Option<Vec<Key>> = None;
            for id in self.origins(*receiver) {
                let Some((action, keys)) = self.handlers.get(&id) else {
                    common = None;
                    break;
                };
                let retained = common.get_or_insert_with(|| keys.clone());
                retained.retain(|key| {
                    if !mask.allows(key.0) || !keys.contains(key) {
                        return false;
                    }
                    let mut resumed = false;
                    visit(
                        id,
                        |i| {
                            if self.handled.get(&i).is_some_and(|v| v.contains(key)) {
                                &[]
                            } else {
                                &self.rows[i]
                            }
                        },
                        |i| resumed |= i == *action,
                    );
                    !resumed
                });
            }
            if let Some(keys) = common
                && !keys.is_empty()
            {
                self.handled.insert(site, keys);
            }
        }
    }
}

impl Boundary {
    pub(super) fn correlate(&mut self, g: &Graph) {
        let mut sites = Vec::new();
        for (&site, (receiver, _)) in &g.calls {
            let mut targets = Vec::new();
            visit(
                *receiver,
                |i| g.forwarded.get(&i).map_or(&[], Vec::as_slice),
                |i| {
                    if self.tails.contains_key(&i) {
                        targets.push(i);
                    }
                },
            );
            if targets.is_empty() {
                continue;
            }
            let mut sources = Vec::new();
            visit(
                site,
                |i| &g.rows[i],
                |i| {
                    if self.tails.contains_key(&i) {
                        sources.push(i);
                    }
                },
            );
            if sources.is_empty() {
                continue;
            }
            // The argument can be removed by a unique consumer. If a
            // branch may instead call a strict value it can also escape.
            if let [target] = targets.as_slice() {
                self.consumers.insert(site, *target);
            }
            self.through.insert(site, sources);
            sites.push((site, targets));
        }
        // In f (g x), f receives the result of g. Keep x -> g -> f in
        // the plan, but x is not another independent input of f.
        for (site, targets) in sites {
            let mut immediate = Vec::new();
            let sources = if self.consumers.len() > 1 {
                visit(
                    site,
                    |i| {
                        if i != site && self.consumers.contains_key(&i) {
                            &[]
                        } else {
                            &g.rows[i]
                        }
                    },
                    |i| {
                        if self.tails.contains_key(&i) {
                            immediate.push(i);
                        }
                    },
                );
                &immediate
            } else {
                &self.through[&site]
            };
            for target in targets {
                let inputs = self.inputs.entry(target).or_default();
                inputs.extend_from_slice(sources);
                inputs.sort_unstable();
                inputs.dedup();
            }
        }
    }

    // Project only the filters between this particular origin and the
    // result. A caller reopens the graph with its own actual consumers.
    pub(super) fn plan(&self, g: &Graph, from: Id, to: Id) -> Option<Box<Plan>> {
        if self.consumers.is_empty() {
            return None;
        }
        let hidden = Permission::Hidden;
        let mask = g.contract(from).map_or(&hidden, |a| &a.permission);
        let mut cuts = HashMap::new();
        let mut dynamic = false;
        visit(
            to,
            |i| &g.rows[i],
            |i| {
                if let Some(&receiver) = self.consumers.get(&i) {
                    if self.through[&i].contains(&from) {
                        let inner = &g.calls[&i].1;
                        cuts.insert(i, Transfer::Consume(receiver, mask.intersect(inner)));
                        dynamic = true;
                    }
                } else if let Some(keys) = g.handled.get(&i) {
                    let removed: Vec<_> =
                        keys.iter().copied().filter(|k| mask.allows(k.0)).collect();
                    if !removed.is_empty() {
                        cuts.insert(i, Transfer::Remove(removed));
                    }
                }
            },
        );
        if !dynamic {
            return None;
        }
        let mut ids = vec![from, to];
        ids.extend(cuts.keys().copied());
        ids[2..].sort_unstable();
        let index: HashMap<_, _> = ids.iter().enumerate().map(|(i, &id)| (id, i)).collect();
        let mut nodes = Vec::new();
        for &id in &ids[1..] {
            let mut incoming = Vec::new();
            let mut seen = HashSet::new();
            let mut work = g.rows[id].clone();
            while let Some(i) = work.pop() {
                if seen.insert(i) {
                    if let Some(&j) = index.get(&i) {
                        incoming.push(j);
                    } else {
                        work.extend_from_slice(&g.rows[i]);
                    }
                }
            }
            nodes.push((incoming, cuts.remove(&id).unwrap_or(Transfer::Copy)));
        }
        Some(Box::new(Plan { nodes }))
    }
}
