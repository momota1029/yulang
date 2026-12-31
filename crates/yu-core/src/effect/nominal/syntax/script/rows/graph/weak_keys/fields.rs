//! WeakFields.precise. An opened named record has a fresh occurrence
//! port before its declared domain. Walk the stored type once per sign
//! to recover the shared inputs of the declaration itself.
use super::*;

impl Bindings {
    pub(in super::super::super) fn declared(
        &mut self,
        ty: &Ty,
        owner: usize,
        shared: &stored::Slots,
    ) {
        let mut seen = HashSet::new();
        let mut stack = vec![(ty, true)];
        #[cfg(test)]
        let mut visits = Vec::new();
        #[cfg(test)]
        let mut inputs = Vec::new();
        while let Some((t, pos)) = stack.pop() {
            let key = (std::ptr::from_ref(t), pos);
            if !seen.insert(key) {
                continue;
            }
            #[cfg(test)]
            visits.push(key);
            match t {
                Ty::Arrow(dom, _, cod) => {
                    stack.push((cod, pos));
                    stack.push((dom, !pos));
                }
                Ty::Product(fields, layout)
                    if layout.spread.is_none() && layout.sources.is_empty() =>
                {
                    stack.extend(fields.values().map(|part| (part, pos)));
                }
                Ty::Input(slot, _) if !pos => {
                    if let Some(&port) = shared.values.get(&(owner, *slot)) {
                        self.declared.insert(port);
                        #[cfg(test)]
                        inputs.push(port);
                    }
                }
                _ => {}
            }
        }
        #[cfg(test)]
        observations::shape(&mut self.traces, ty, owner, shared, &visits, &inputs);
    }

    // WeakFields.members. Later calls may turn one input into a
    // product. Follow just its exposed children, once per module wave.
    pub(super) fn inputs(&self, g: &Graph, open: &HashSet<Id>) -> HashSet<Id> {
        let mut seen = HashSet::new();
        let mut pending: Vec<_> = self.declared.iter().copied().collect();
        #[cfg(test)]
        let mut visits = Vec::new();
        while let Some(i) = pending.pop() {
            if !seen.insert(i) {
                continue;
            }
            #[cfg(test)]
            visits.push(i);
            if let Some(parts) = g.products.get(&i) {
                let tuple = product::tuple(parts);
                pending.extend(
                    parts
                        .iter()
                        .filter_map(|(key, &port)| (tuple || g.exposes(i, key)).then_some(port)),
                );
            }
        }
        seen.extend(open);
        seen.retain(|&i| !g.ports[i].annotated());
        #[cfg(test)]
        observations::inputs(self, g, open, &visits, &seen);
        seen
    }
}
