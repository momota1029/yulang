//! Indexed writes contribute lower bounds to an invariant list element.
//! An open reference may get the layout of its dynamic fields at a call.
use super::*;

impl Graph {
    // When independent shape closure failed on the two arms of an
    // assignment, try the same structural lower bounds as a branch
    // result. Leave any shared or demanded join to the ordinary solver.
    pub(super) fn separate_write_arms(&mut self, mut joins: PortSet) -> bool {
        for &(from, to) in &self.pending {
            joins.remove(&from);
            if joins.contains(&to) && !self.closed_product(from) {
                joins.remove(&to);
            }
        }
        if joins.is_empty() {
            return false;
        }
        self.pending.retain(|&(from, to)| {
            if joins.contains(&to) {
                self.product_bounds.entry(to).or_default().push(from);
                false
            } else {
                true
            }
        });
        true
    }

    // Connect only the list heads. Follow a pending positional read
    // backwards, so a projection on an unrelated list cannot constrain
    // the shape of this write.
    pub(super) fn tuple_write_demands(&mut self, targets: impl Iterator<Item = Id>) -> PortSet {
        let mut receivers: PortSet = targets.collect();
        if receivers.is_empty() {
            return receivers;
        }
        let mut reads = self.probe();
        for &center in &receivers {
            let item = reads.port();
            let list = reads.indexed_sequence(item);
            reads.flow(center, list);
        }
        if reads.prepare_shapes(None) != Some(true) {
            return PortSet::default();
        }
        let mut projected = PortSet::default();
        let mut work = self.tuple_reads.clone();
        while let Some(id) = work.pop() {
            if projected.insert(id) {
                work.extend_from_slice(&reads.ports[id].before);
            }
        }
        receivers.retain(|center| {
            reads.lists.get(center).is_some_and(|id| {
                projected.contains(id)
                    || reads.products.get(id).is_some_and(|xs| product::tuple(xs))
            })
        });
        receivers
    }

    // A tuple pattern or projection needs the arity. Give the reader
    // that outer tuple while keeping structural lower bounds on each
    // child separate until the caller supplies its actual element type.
    pub(super) fn write_product(&mut self, evidence: &Self, item: Id, rhs: Id, projected: bool) {
        if projected
            && let Some(fields) = self.products.get(&rhs).cloned()
            && product::tuple(&fields)
        {
            let mut shell = Product::default();
            for (k, &v) in &fields {
                let child = self.port();
                if evidence.products.contains_key(&v) {
                    self.structure_bound(child, v);
                } else {
                    self.flow(v, child);
                }
                shell.insert(k.clone(), child);
            }
            self.product(item, shell, true);
        } else {
            self.structure_bound(item, rhs);
        }
    }
}
