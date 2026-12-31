//! §4.3. A spread has a private demand for its tail. Share the
//! payload ports of the surviving fields and route presence checks
//! along the same path. Shadowed keys are absent from this demand.
use super::*;

impl Width {
    pub(in super::super) fn spreads(
        &mut self,
        g: &mut Graph,
        shapes: &shape::Classes,
        expanded: &mut ExpandedPorts,
    ) -> Option<()> {
        for (&out, spread) in &g.spreads {
            let tail = spread.tail;
            let mut inherited = Product::new();
            for (k, &child) in shapes.product(out)? {
                if !spread.fixed.contains(k) {
                    if expanded.len() >= TREE_LIMIT {
                        return None;
                    }
                    inherited.insert(k.clone(), shapes.len() + expanded.len());
                    expanded.push(child);
                }
            }
            let fields = g.products.get_mut(&out)?;
            let inherited = product::FieldPorts::from(inherited);
            if fields.is_empty() {
                *fields = inherited.clone();
            } else if !inherited.is_empty() {
                fields
                    .edit()
                    .extend(inherited.iter().map(|(k, &v)| (k.clone(), v)));
            }
            Graph::insert_product_at(&mut g.ports, &mut g.products, tail, inherited);
            self.before.insert(out, smallvec::smallvec![tail]);
            self.after.insert(tail, smallvec::smallvec![out]);
        }
        while g.ports.len() < shapes.len() + expanded.len() {
            g.port();
        }
        Some(())
    }

    // Only a tail reaching an actual parameter stays open after
    // substitution. Known literal spreads have a finite field list.
    pub(super) fn mark_open(&self, g: &mut Graph, inputs: &PortSet) {
        let mut seen = HashSet::new();
        let mut todo: Vec<_> = g.spreads.values().map(|s| s.tail).collect();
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
