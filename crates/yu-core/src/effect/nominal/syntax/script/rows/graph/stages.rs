//! §7.3. A computation may feed zero, one or several result arrows.
//! Keep each consumer's own emissions separate from these gated edges.
//! ScriptRowStages.graph_exact characterizes one stage's projection.
use super::*;

struct Gate {
    row: Id,
    call: Id,
    // Each pair is a path query (computation input, observed result).
    routes: Vec<(Id, Id)>,
}

impl Graph {
    pub(super) fn resolve_consumers(&mut self) {
        if self.calls.is_empty() || self.computations.is_empty() {
            return;
        }
        let known: HashMap<_, _> = self
            .ports
            .iter()
            .filter_map(|p| {
                let a = p.arrow_in(&self.arrows)?;
                Some((a.latent, (*self.computations.get(&a.input)?, a.output)))
            })
            .collect();
        let mut gates = Vec::new();
        let mut resolved = HashSet::new();
        let mut sites: Vec<_> = self.calls.keys().copied().collect();
        sites.sort_unstable();
        for site in sites {
            let sources = self.call_sources(self.calls[&site].0);
            if sources.is_empty() {
                continue;
            }
            let mut direct = Vec::new();
            let mut strict = false;
            let mut later = std::collections::BTreeMap::<Id, Vec<_>>::new();
            for id in sources {
                let Some(&(action, output)) = known.get(&id) else {
                    // A strict value (or an as yet unknown callback) can
                    // execute the entire computation at the current stage.
                    strict = true;
                    continue;
                };
                direct.push((action, id));
                if !self.leaf(output) {
                    self.interface([output], |i, pos| {
                        if pos
                            && let Some(a) = self.arrow_at(i)
                            && a.latent != id
                        {
                            later.entry(a.latent).or_default().push((action, a.latent));
                        }
                    });
                }
            }
            if !direct.is_empty() {
                resolved.insert(site);
            }
            if !strict {
                gates.push(Gate {
                    row: site,
                    call: site,
                    routes: direct,
                });
            }
            // Delayed uses start at the original input. They cannot
            // depend on the argument having reached the first result.
            for (dst, routes) in later {
                let row = self.row();
                if self.callback_rows.contains(&site) {
                    self.callback_rows.insert(row);
                }
                self.rows[row] = self.rows[site].clone();
                self.include(row, dst);
                gates.push(Gate {
                    row,
                    call: site,
                    routes,
                });
            }
        }
        if gates.is_empty() {
            return;
        }
        let absent = self.closed_gates(&gates, None);
        for &row in &absent {
            self.rows[row].clear();
        }
        gates.retain(|g| !absent.contains(&g.row));
        if gates.is_empty() {
            return;
        }
        let mut tests: Vec<_> = self.handled.values().flatten().copied().collect();
        tests.sort_unstable();
        tests.dedup();
        for key in tests {
            for row in self.closed_gates(&gates, Some(key)) {
                self.handled.edit().entry(row).or_default().push(key);
            }
        }
        self.preserve_callbacks(&gates, &resolved);
    }

    // A stage can route its argument through a still unknown callback.
    // Copy those tests, with the outer protection, before exporting the
    // next scheme. Snapshot every plan before changing any edges.
    fn preserve_callbacks(&mut self, gates: &[Gate], resolved: &HashSet<Id>) {
        if resolved.len() == self.calls.len() {
            return;
        }
        let mut updates = Vec::new();
        let mut walk = plans::Walk::default();
        for gate in gates {
            let mask = &self.calls[&gate.call].1;
            let mut plans = Vec::new();
            for &(from, to) in &gate.routes {
                let Some(plan) = self.project_plan(
                    &mut walk,
                    &[from],
                    to,
                    mask,
                    |site| {
                        let (receiver, _) = self.calls.get(&site)?;
                        (!resolved.contains(&site) && self.depends_on(site, from))
                            .then_some(*receiver)
                    },
                    false,
                ) else {
                    continue;
                };
                if plan.reaches(|_| true) {
                    plans.push(plan);
                }
            }
            if plans.iter().any(|p| {
                p.nodes
                    .iter()
                    .any(|(_, t)| matches!(t, Transfer::Consume(..)))
            }) {
                updates.push((gate.row, plans));
            }
        }
        for (row, plans) in updates {
            let src = self.row();
            if self.callback_rows.contains(&row) {
                self.callback_rows.insert(src);
            }
            self.rows[src] = std::mem::take(&mut self.rows[row]);
            for plan in plans {
                plan.install(self, src, row, |_, i| i);
            }
        }
    }

    // Least solution: a consumer may itself call another consumer.
    // An edge only opens on a path that doesn't need that edge as
    // evidence. The first pass tests existence even for protected keys.
    fn closed_gates(&self, gates: &[Gate], key: Option<Key>) -> HashSet<Id> {
        let mut closed: HashSet<_> = gates
            .iter()
            .filter(|gate| key.is_none_or(|k| self.calls[&gate.call].1.allows(k.0)))
            .map(|g| g.row)
            .collect();
        if closed.is_empty() {
            return closed;
        }
        // Pause a search at a closed gate and wake it only when an
        // independently established path opens that gate. Every
        // (query, row) is explored at most once, even through cycles.
        let mut work = Vec::new();
        let mut waiting = HashMap::<Id, Vec<_>>::new();
        let mut seen = HashSet::new();
        for gate in gates {
            if closed.contains(&gate.row) {
                for &(from, to) in &gate.routes {
                    work.push((gate.row, from, to));
                }
            }
        }
        #[cfg(test)]
        let queries = work.clone();
        while let Some((gate, from, i)) = work.pop() {
            if !closed.contains(&gate)
                || key.is_some_and(|k| self.handled.get(&i).is_some_and(|xs| xs.contains(&k)))
            {
                continue;
            }
            if closed.contains(&i) {
                waiting.entry(i).or_default().push((gate, from, i));
                continue;
            }
            if i == from {
                closed.remove(&gate);
                if let Some(blocked) = waiting.remove(&gate) {
                    work.extend(blocked);
                }
            } else if seen.insert((gate, from, i)) {
                work.extend(self.rows[i].iter().map(|&prev| (gate, from, prev)));
            }
        }
        #[cfg(test)]
        certificate::stages::record(self, key, queries, &closed);
        closed
    }
}
