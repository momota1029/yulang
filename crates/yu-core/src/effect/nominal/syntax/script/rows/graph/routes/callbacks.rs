//! Walk callback domains and results after the SCC has settled.
use super::*;

impl Graph {
    // §10.3.4. Every pair of arrow inputs reverses the direction
    // twice. Carry each enclosing grant independently, so a shared
    // subgraph or a cycle cannot enumerate paths. An open grant still
    // needs to discover the next pair, which may itself be hidden.
    pub(super) fn callback_boundaries(&mut self, listeners: &HashSet<Id>) {
        let mut work = Vec::new();
        #[cfg(test)]
        let mut trace = observations::callbacks::Trace::begin(self);
        for &Parameter {
            arrow: a, declared, ..
        } in self.parameters.iter()
        {
            // Determine *which* functions arrive only once the shapes
            // have settled. For a polymorphic identity the entire input
            // may instead be forwarded out again without being called.
            if self.leaf(a.input) {
                continue;
            }
            let mut returned = HashSet::new();
            if !a.output.value().is_some_and(|i| self.leaf(i)) {
                self.result_rows(a.output, |r| {
                    returned.insert(r);
                });
            }
            self.scan_arrows(a.input.into(), false, |q| {
                let q = q.ordinary();
                let active = returned.is_empty() || self.called_before_return(q.latent, &returned);
                #[cfg(test)]
                trace.mark(q, active);
                if active {
                    work.push((q.latent, q, a.output, declared));
                }
            });
            #[cfg(test)]
            trace.seed(self, a, declared, &returned, &work);
        }
        let mut seen = HashSet::new();
        let mut cuts = Vec::<(Arrow, Vec<Id>)>::new();
        let mut indices = HashMap::new();
        while let Some((owner, q, result, declared)) = work.pop() {
            if !seen.insert((owner, q.input, q.output, q.latent, result, declared)) {
                continue;
            }
            #[cfg(test)]
            trace.pop(work.len());
            let glob = self
                .contract(owner)
                .is_some_and(|g| g.permission == Permission::Glob);
            let mut results = HashSet::new();
            if !self.leaf(q.output) {
                let mut returned = HashSet::new();
                self.result_rows(result, |r| {
                    returned.insert(r);
                });
                self.value_arrows(q.output, |r| {
                    results.insert(r.latent);
                    let active = self.called_before_return(r.latent, &returned);
                    #[cfg(test)]
                    trace.mark(r, active);
                    if active {
                        work.push((owner, r, result, declared));
                    }
                });
            }
            if !self.leaf(q.input) {
                self.value_arrows(q.input, |f| {
                    let leaf = self.leaf(f.input);
                    let active = !leaf
                        && (results.is_empty() || self.called_before_return(f.latent, &results));
                    #[cfg(test)]
                    trace.argument(f, active, leaf);
                    if !active {
                        return;
                    }
                    if !glob {
                        let index =
                            *indices
                                .entry((f.input, f.output, f.latent))
                                .or_insert_with(|| {
                                    cuts.push((f, Vec::new()));
                                    cuts.len() - 1
                                });
                        cuts[index].1.push(owner);
                        #[cfg(test)]
                        trace.request(f, owner);
                    }
                    self.value_arrows(f.input, |x| {
                        #[cfg(test)]
                        trace.nested(x);
                        work.push((owner, x, f.output.into(), declared));
                        if x.latent < declared {
                            work.push((x.latent, x, f.output.into(), declared));
                        }
                    });
                });
            }
            #[cfg(test)]
            trace.visit(self, (owner, q, result, declared), glob, &work);
        }
        for (f, mut grants) in cuts {
            grants.sort_unstable();
            grants.dedup();
            #[cfg(test)]
            trace.cut(f, &grants);
            self.parameter_boundary(f.into(), &grants, listeners);
        }
        #[cfg(test)]
        trace.finish(self);
    }

    // Forwarding f back through the result cancels the crossing before
    // a later application supplies its argument. A separate call inside
    // q still crosses it, even if the same f also comes back as a value.
    fn called_before_return(&self, start: Id, results: &HashSet<Id>) -> bool {
        #[cfg(test)]
        let mut order = Vec::new();
        let mut work: ExpandedPorts = smallvec::smallvec![start];
        let mut seen = VisitMarks::default();
        while let Some(i) = work.pop() {
            if results.contains(&i) || !seen.insert(i) {
                continue;
            }
            #[cfg(test)]
            order.push(i);
            for &to in &self.next[i] {
                if !self
                    .forwarding(to)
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
}
