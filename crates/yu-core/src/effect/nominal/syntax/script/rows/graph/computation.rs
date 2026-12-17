//! §5.5c, §7.3. Calls have two independent sources of effects. The
//! callee's own row is never filtered by its treatment of the argument.
use super::*;
use project::Boundary;
#[cfg(test)]
pub(super) mod observations;

impl Graph {
    // Reopening an arrow preserves its argument contract even inside
    // a record origin or a default template. Only local grants are
    // evidence for method lookup (Graph::known).
    pub(super) fn contract(&self, row: Id) -> Option<&Grant> {
        self.grants.get(&row).or_else(|| self.opened.get(&row))
    }

    // A lexical capture retains the latent permission of the
    // original callback. Only a call in the local body emits its row.
    pub(in super::super) fn capture_callback(&mut self, outer: &Graph, value: Id, input: Id) {
        let Some(arrow) = outer.ports[value].arrow else {
            return;
        };
        if let Some(grant) = outer.grants.get(&arrow.latent) {
            let latent = self.materialize(input).latent;
            self.grants.insert(latent, grant.clone());
        } else if let Some(grant) = outer.opened.get(&arrow.latent) {
            let latent = self.materialize(input).latent;
            self.opened.insert(latent, grant.clone());
        }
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

    // When an application returns a function, value flow can give the
    // returned arrow a fresh domain port. Transport an agreed callback
    // grant across that alias only. Passing a function to an annotated
    // parameter never grants that permission to the enclosing function.
    pub(super) fn forward_callback_grants(&mut self) {
        if self.forwarded.is_empty() || (self.opened.is_empty() && self.grants.is_empty()) {
            return;
        }
        let mut aliases = Vec::new();
        self.interface(self.members.iter().copied(), |i, pos| {
            if pos
                && let Some(a) = self.ports[i].arrow
                && self.forwarded.contains_key(&a.latent)
                && self.ports[a.input].arrow.is_some()
            {
                aliases.push(a);
            }
        });
        if aliases.is_empty() {
            return;
        }
        let domains: HashMap<_, _> = self
            .ports
            .iter()
            .filter_map(|p| {
                let a = p.arrow?;
                Some((a.latent, a.input))
            })
            .collect();
        let mut inherited = HashMap::<Id, Option<Grant>>::new();
        for alias in aliases {
            let mut target = alias.input;
            let Some(mut sources) = self
                .origins(alias.latent)
                .into_iter()
                .map(|i| domains.get(&i).copied())
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            let mut visited = HashSet::new();
            while let Some(dest) = self.ports[target].arrow {
                if !visited.insert(target) {
                    break;
                }
                let Some(inputs) = sources
                    .iter()
                    .map(|&i| self.ports[i].arrow)
                    .collect::<Option<Vec<_>>>()
                else {
                    break;
                };
                if self.contract(dest.latent).is_none() {
                    for input in &inputs {
                        let grant = self.contract(input.latent);
                        let common = inherited
                            .entry(dest.latent)
                            .or_insert_with(|| grant.cloned());
                        if common.as_ref() != grant {
                            *common = None;
                        }
                    }
                }
                target = dest.output;
                sources = inputs.iter().map(|a| a.output).collect();
            }
        }
        self.opened.extend(
            inherited
                .into_iter()
                .filter_map(|(id, grant)| Some((id, grant?))),
        );
    }

    pub(super) fn origins(&self, receiver: Id) -> Vec<Id> {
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
}

// The nearest-consumer graph factors the relation between origins
// and sites. Batch projection needs just the union of live sites.
// Individual projections request the slice of one origin on demand.
#[derive(Default)]
pub(super) struct Relays {
    starts: HashMap<Id, Vec<Id>>,
    next: HashMap<Id, Vec<Id>>,
    live: Vec<bool>,
    #[cfg(test)]
    pub(super) evidence: Option<observations::Evidence>,
}

impl Relays {
    fn mark(&mut self, size: usize, work: &mut Vec<Id>) {
        self.live.resize(size, false);
        work.extend(self.starts.values().flatten().copied());
        while let Some(site) = work.pop() {
            if std::mem::replace(&mut self.live[site], true) {
                continue;
            }
            #[cfg(test)]
            if let Some(log) = &mut self.evidence {
                log.order.push(site);
            }
            if let Some(dests) = self.next.get(&site) {
                work.extend_from_slice(dests);
            }
        }
    }

    pub(super) fn live(&self, site: Id) -> bool {
        self.live.get(site).copied().unwrap_or(false)
    }

    pub(super) fn reached(&self, src: Id) -> HashSet<Id> {
        let mut seen = HashSet::new();
        let Some(seeds) = self.starts.get(&src) else {
            return seen;
        };
        let mut work = seeds.clone();
        while let Some(site) = work.pop() {
            if !seen.insert(site) {
                continue;
            }
            #[cfg(test)]
            if let Some(log) = &self.evidence {
                log.reached.borrow_mut().push(site);
            }
            if let Some(dests) = self.next.get(&site) {
                work.extend_from_slice(dests);
            }
        }
        seen
    }
}

impl Boundary {
    pub(super) fn correlate(&mut self, g: &Graph) {
        #[cfg(test)]
        if observations::active() {
            self.through.evidence = Some(Default::default());
        }
        self.relay_inputs(g);
        #[cfg(test)]
        if let Some(mut log) = self.through.evidence.take() {
            log.record(self, g);
            self.through.evidence = Some(log);
        }
    }

    fn relay_inputs(&mut self, g: &Graph) {
        if self.tails.is_empty() || g.calls.is_empty() {
            return;
        }
        // Calls sharing a receiver share its targets, not their inputs.
        let mut receivers = HashMap::new();
        let mut sites = Vec::new();
        for (&site, &(receiver, _)) in &g.calls {
            let (targets, bypass) = receivers.entry(receiver).or_insert_with(|| {
                let mut targets = Vec::new();
                let mut bypass = false;
                #[cfg(test)]
                let mut order = Vec::new();
                visit(
                    receiver,
                    |i| g.forwarded.get(&i).map_or(&[], Vec::as_slice),
                    |i| {
                        #[cfg(test)]
                        if self.through.evidence.is_some() {
                            order.push(i);
                        }
                        if self.tails.contains_key(&i) {
                            targets.push(i);
                        } else if !g.forwarded.contains_key(&i) {
                            bypass = true;
                        }
                    },
                );
                #[cfg(test)]
                if let Some(log) = &mut self.through.evidence {
                    log.reports.push((receiver, order, targets.clone(), bypass));
                }
                (targets, bypass)
            });
            if targets.is_empty() {
                continue;
            }
            // Even an argument with only concrete operations may be
            // consumed. A strict alternative prevents that deduction.
            if !*bypass && let [target] = targets.as_slice() {
                self.consumers.insert(site, *target);
            }
            sites.push((site, receiver));
        }
        #[cfg(test)]
        if let Some(log) = &mut self.through.evidence {
            log.sites.clone_from(&sites);
        }
        if sites.is_empty() {
            return;
        }
        if !self.consumers.is_empty() {
            for (start, op) in &g.operations {
                self.emitted
                    .entry((op.parent, op.op))
                    .or_default()
                    .push(*start);
            }
        }

        // In f (g x), x reaches f via g but is not a second direct
        // input of f. Walk only to the nearest intervening consumers.
        let mut seen = vec![Id::MAX; g.rows.len()];
        let mut stack = Vec::new();
        let mut tail = vec![false; g.rows.len()];
        for &i in self.tails.keys() {
            tail[i] = true;
        }
        let mut cut = vec![false; g.rows.len()];
        if self.consumers.len() > 1 {
            for &i in self.consumers.keys() {
                cut[i] = true;
            }
        }
        for &(site, receiver) in &sites {
            #[cfg(test)]
            if let Some(log) = &mut self.through.evidence {
                log.visits.push((site, Vec::new()));
            }
            stack.push(site);
            while let Some(i) = stack.pop() {
                if std::mem::replace(&mut seen[i], site) == site {
                    continue;
                }
                #[cfg(test)]
                if let Some(log) = &mut self.through.evidence {
                    log.visits.last_mut().unwrap().1.push(i);
                }
                if tail[i] {
                    self.through.starts.entry(i).or_default().push(site);
                    for &target in &receivers[&receiver].0 {
                        self.inputs.entry(target).or_default().push(i);
                    }
                }
                if i != site && cut[i] {
                    self.through.next.entry(i).or_default().push(site);
                } else {
                    stack.extend_from_slice(&g.rows[i]);
                }
            }
        }
        // Projection.live_exact. Mark all sites fed by at least one input.
        self.through.mark(g.rows.len(), &mut stack);
        // Preserve an empty input set for a receiver fed only via
        // consumers. Normalize once per target, not once per call.
        for (site, receiver) in sites {
            if self.through.live(site) {
                for &target in &receivers[&receiver].0 {
                    self.inputs.entry(target).or_default();
                }
            }
        }
        for inputs in self.inputs.values_mut() {
            inputs.sort_unstable();
            inputs.dedup();
        }
    }
}
