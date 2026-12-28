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

    // Connect only the list heads. A forwarded Index demand can
    // then reveal a named record or a tuple. Trace positional reads
    // backwards so a projection on another list has no effect here.
    pub(super) fn product_write_demands(&mut self, targets: impl Iterator<Item = Id>) -> PortSet {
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
            reads
                .lists
                .get(center)
                .is_some_and(|id| projected.contains(id) || reads.products.contains_key(id))
        });
        receivers
    }

    // A tuple pattern or projection needs the arity. Give the reader
    // that outer tuple while keeping structural lower bounds on each
    // child separate until the caller supplies its actual element type.
    pub(super) fn write_product(&mut self, evidence: &Self, item: Id, rhs: Id, projected: bool) {
        if projected && let Some(fields) = self.products.get(&rhs).cloned() {
            if !product::tuple(&fields) {
                // A named read has already supplied its field demands.
                // Check width and the fields of the replacement against
                // them just as for a record known before the write.
                self.flow(rhs, item);
                return;
            }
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
