//! §5.1, ScriptRows.Local.Scope.universal. Test both directions of
//! flow after decomposing products, before projecting annotations.
//! No local variable is ever put into a generalized scheme.
use super::*;

impl Graph {
    // §5.1. A finite set of handled operations cannot close an arbitrary
    // rigid row. Check reachability before projection can erase its name.
    pub(super) fn check_row_scopes(&self) -> bool {
        if self.local_rows.is_empty() {
            return true;
        }
        let mut outer = shared::Ports::new(self).rows;
        outer.extend_from_slice(&self.pure_rows);
        let exposed = |roots: &[Id], sinks: &mut Vec<Id>| {
            self.interface(roots.iter().copied(), |i, _| {
                if let Some(a) = self.ports[i].arrow {
                    sinks.push(a.latent);
                    if let Some(r) = self.computations.get(&a.input) {
                        sinks.extend_from_slice(self.paths(r));
                    }
                }
            });
        };
        exposed(&self.members, &mut outer);
        for (locals, now, out) in &self.local_rows {
            let mut work = outer.clone();
            work.push(*now);
            exposed(&[*out], &mut work);
            self.exposed_packets(&mut work);
            let mut seen = HashSet::new();
            while let Some(i) = work.pop() {
                if locals.contains(&i) {
                    return false;
                }
                // A universal field may forward exactly the row bound
                // by that field. This edge discharges no other variable
                // and the ordinary row solver still checks concrete ops.
                if self
                    .field_limits
                    .get(&i)
                    .is_some_and(|id| locals.contains(id))
                {
                    continue;
                }
                if seen.insert(i) {
                    work.extend_from_slice(&self.rows[i]);
                }
            }
        }
        true
    }

    pub(in super::super) fn rigid(&mut self, result: Id) -> Id {
        let id = self.port();
        self.rigid.push((id, result));
        id
    }

    pub(in super::super) fn close_rigid(&mut self, id: Id, out: Id) {
        // Check the actual arm before its result joins other paths.
        let slot = self.rigid.binary_search_by_key(&id, |&(i, _)| i).unwrap();
        self.rigid[slot].1 = out;
    }

    // A recursive or conflicting skeleton may already contain a
    // definite local type error (e.g. k [x] for x : α, k : α → t).
    // Preserve the directed constraints when shape closure stops.
    pub(super) fn local_conflict(&mut self) -> bool {
        if self.rigid.is_empty() {
            return false;
        }
        for &(from, to) in &self.pending {
            self.ports[to].before.push(from);
        }
        !self.check_locals()
    }

    pub(super) fn check_locals(&mut self) -> bool {
        if self.rigid.is_empty() {
            return true;
        }
        let mut sources = vec![false; self.ports.len()];
        let mut sinks = vec![false; self.ports.len()];
        let mut next = vec![Vec::new(); self.ports.len()];
        for (i, p) in self.ports.iter().enumerate() {
            for &j in &p.before {
                next[j].push(i);
            }
            let structured = !self.leaf(i);
            sources[i] = p.lower != Bound::NEVER || structured;
            sinks[i] = p.upper.is_some() || structured;
        }
        // A role dictionary is an observation of its receiver. An
        // unresolved result cannot stand in for a caller-chosen type.
        for &(i, j, _) in &self.operators {
            sinks[i] = true;
            sources[j] = true;
        }
        // A shape probe can precede the positional argument edge. At
        // that point a dictionary which needs its key is still pending.
        // Only the fully connected graph can reject a rigid observation.
        if !self.probing {
            for &(i, ref key, j) in &self.elements {
                sinks[i] = true;
                if let Some(k) = key {
                    sinks[k.port] = true;
                    for &(input, _) in &k.consumed {
                        sinks[input] = true;
                    }
                }
                sources[j] = true;
            }
        }
        for &(i, _) in &self.displays {
            sinks[i] = true;
        }
        for &(a, b, _) in &self.comparisons {
            sinks[a] = true;
            sinks[b] = true;
        }
        self.mark_interface(self.members.iter().copied(), |id, pos| {
            if let Some(a) = self.ports[id].arrow {
                for site in self.family_sites(a, pos) {
                    for (end, positive) in [
                        (site.payload, site.action.is_none()),
                        (site.reply, site.action.is_some() || site.consumed),
                    ] {
                        if let Some((_, value)) = end {
                            self.mark_interface([value], |i, direct| {
                                if direct == positive {
                                    sinks[i] = true;
                                } else {
                                    sources[i] = true;
                                }
                            });
                        }
                    }
                }
            }
            if pos {
                sinks[id] = true;
            } else {
                sources[id] = true;
            }
        });
        for i in shared::Ports::new(self).leaves {
            sources[i] = true;
            sinks[i] = true;
        }
        for &(id, _) in &self.rigid {
            if sources[id] || sinks[id] {
                return false;
            }
            sources[id] = true;
        }

        // An inner catch may legitimately return an enclosing arm's
        // parameter. Close only the variables introduced by this catch.
        let mut seen = vec![None; self.ports.len()];
        let mut work = Vec::new();
        for &(id, result) in &self.rigid {
            let mut returns = Vec::new();
            let mut arguments = Vec::new();
            self.interface([result], |i, pos| {
                if pos {
                    returns.push(i);
                    if let Some(a) = self.ports[i].arrow {
                        self.captured_ports(a.latent, &mut work);
                    }
                } else {
                    arguments.push(i);
                }
            });
            if !work.is_empty() {
                self.interface(work.drain(..), |i, _| {
                    returns.push(i);
                    arguments.push(i);
                });
            }
            sources[id] = false;
            work.push(id);
            while let Some(i) = work.pop() {
                if sources[i] {
                    return false;
                }
                if seen[i] != Some((id, false)) {
                    seen[i] = Some((id, false));
                    work.extend_from_slice(&self.ports[i].before);
                }
            }
            if arguments.iter().any(|&i| seen[i] == Some((id, false))) {
                return false;
            }
            work.push(id);
            while let Some(i) = work.pop() {
                if sinks[i] {
                    return false;
                }
                if seen[i] != Some((id, true)) {
                    seen[i] = Some((id, true));
                    work.extend_from_slice(&next[i]);
                }
            }
            if returns.iter().any(|&i| seen[i] == Some((id, true))) {
                return false;
            }

            #[cfg(test)]
            if self.rigid.len() == 1 {
                self.local_report =
                    Some(self.scope_report(id, &sources, &sinks, arguments, returns));
            }
            sources[id] = true;
        }
        true
    }

    #[cfg(test)]
    fn scope_report(
        &self,
        id: Id,
        sources: &[bool],
        sinks: &[bool],
        mut arguments: Vec<Id>,
        mut returns: Vec<Id>,
    ) -> Box<str> {
        let mut edges = Vec::new();
        for (i, p) in self.ports.iter().enumerate() {
            edges.extend(p.before.iter().map(|&j| (j, i)));
            if sources[i] {
                arguments.push(i);
            }
            if sinks[i] {
                returns.push(i);
            }
        }
        arguments.sort_unstable();
        arguments.dedup();
        returns.sort_unstable();
        returns.dedup();
        format!("⟨{id},{arguments:?},{returns:?}⟩,{edges:?}").into_boxed_str()
    }
}
