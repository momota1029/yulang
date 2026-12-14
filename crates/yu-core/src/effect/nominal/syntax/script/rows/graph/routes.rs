//! ScriptRowPermissions.Filtered.summary_exact. Probe only keys which
//! occur on a subtraction edge. A bypass, including an invocation of a
//! shallow continuation, restores that key in the join.
use super::*;

impl Graph {
    pub(super) fn propagate(&mut self) {
        if self.operations.is_empty() && self.grants.is_empty() {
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
        let mut work = vec![(root, true)];
        let mut seen = HashSet::new();
        while let Some((i, pos)) = work.pop() {
            if !seen.insert((i, pos)) {
                continue;
            }
            if let Some(a) = self.ports[i].arrow {
                if pos {
                    outputs.push(a.latent);
                    if let Some(&action) = self.computations.get(&a.input) {
                        inputs.push(action);
                    }
                } else if !self.rows[a.latent].is_empty() {
                    inputs.push(a.latent);
                }
                work.extend([(a.input, !pos), (a.output, pos)]);
            } else if let Some(fields) = self.products.get(&i) {
                work.extend(
                    fields
                        .iter()
                        .filter(|(k, _)| pos || self.requires(i, k))
                        .map(|(_, &child)| (child, pos)),
                );
            }
        }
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
                && !self
                    .grants
                    .get(&i)
                    .is_some_and(|g| g.permission.allows(key.0))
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
        if let Some(grant) = self.grants.get(&from) {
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
