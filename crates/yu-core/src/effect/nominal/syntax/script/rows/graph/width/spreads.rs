//! §4.3. A spread has a private demand for its tail. Share the
//! payload ports of the surviving fields and route presence checks
//! along the same path. Shadowed keys are absent from this demand.
use super::*;

impl Width {
    pub(in super::super) fn spreads(
        &mut self,
        g: &mut Graph,
        shapes: &shape::Classes,
        class: &mut Vec<Id>,
    ) -> Option<()> {
        for (&out, spread) in &g.spreads {
            let &[tail] = spread.tails.as_slice() else {
                // Requiring an unknown key from several independent
                // tails would require a disjunction of presence tests.
                for &i in spread.tails.iter().chain([&out]) {
                    self.unresolved |= shapes.product(i)?.keys().any(|k| !spread.fixed.contains(k));
                }
                for &i in &spread.tails {
                    self.after.insert(i, vec![out]);
                }
                self.before.insert(out, spread.tails.clone());
                continue;
            };
            let mut inherited = Product::new();
            for (k, &child) in shapes.product(out)? {
                if !spread.fixed.contains(k) {
                    if class.len() >= shapes.len() + TREE_LIMIT {
                        return None;
                    }
                    inherited.insert(k.clone(), class.len());
                    class.push(child);
                }
            }
            g.products.get_mut(&out)?.extend(inherited.clone());
            g.products.insert(tail, inherited);
            self.before.insert(out, vec![tail]);
            self.after.insert(tail, vec![out]);
        }
        while g.ports.len() < class.len() {
            g.port();
        }
        Some(())
    }

    // Only a tail reaching an actual parameter stays open after
    // substitution. Known literal spreads have a finite field list.
    pub(super) fn mark_open(&self, g: &mut Graph, inputs: &HashSet<Id>) {
        let mut seen = HashSet::new();
        let mut todo: Vec<_> = g.spreads.values().flat_map(|s| &s.tails).copied().collect();
        let mut open = Vec::new();
        while let Some(i) = todo.pop() {
            if seen.insert(i) {
                if inputs.contains(&i) {
                    open.push(i);
                }
                if let Some(ps) = self.before.get(&i) {
                    todo.extend_from_slice(ps);
                }
            }
        }
        while let Some(i) = open.pop() {
            if g.open_records.insert(i)
                && let Some(next) = self.after.get(&i)
            {
                open.extend_from_slice(next);
            }
        }
    }
}

impl Graph {
    // A scheme may carry several open fragments in source order.
    // A use can turn any subset into literals. Resolve those before
    // solving the conditional links, retaining the other fragments.
    pub(in super::super::super) fn resolve_spreads(&mut self) -> Option<bool> {
        loop {
            let mut probe = self.clone();
            let mut width = Width::new(&mut probe);
            if !probe.align_products(&mut width)? {
                return Some(false);
            }
            let mut inputs = HashSet::new();
            probe.interface(probe.members.iter().copied(), |i, pos| {
                if !pos {
                    inputs.insert(i);
                }
            });
            let mut resolved = Vec::new();
            for (&out, s) in &self.spreads {
                if s.tails.len() < 2 {
                    continue;
                }
                let mut record = product::Record::default();
                for (k, &value) in &self.products[&out] {
                    record.field(k.clone(), value);
                }
                let mut changed = false;
                for &tail in &s.tails {
                    let &[base] = width.before.get(&tail)?.as_slice() else {
                        return None;
                    };
                    let mut literal = None;
                    let mut unique = true;
                    visit(
                        base,
                        |i| width.before.get(&i).map_or(&[], Vec::as_slice),
                        |i| {
                            if self.closed_product(i) {
                                unique &= literal.replace(i).is_none();
                            } else if inputs.contains(&i)
                                || self.provided.contains(&i)
                                || !width.before.contains_key(&i)
                            {
                                unique = false;
                            }
                        },
                    );
                    let actual = literal.filter(|_| unique);
                    changed |= actual.is_some();
                    record.extend(self, actual.unwrap_or(base))?;
                }
                if changed {
                    resolved.push((out, record));
                }
            }
            if resolved.is_empty() {
                return (!width.unresolved).then_some(true);
            }
            // Each round removes at least one open fragment.
            for (out, record) in resolved {
                self.spreads.remove(&out);
                record.finish(self, out)?;
            }
            if !self.spreads.values().any(|s| s.tails.len() > 1) {
                return Some(true);
            }
        }
    }
}
