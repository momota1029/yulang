//! Independent residual constraints of a destructuring initializer.
//! StoredReplay.projection_iff. Keep *every* request. Either all the
//! pieces generalize with their own demands or use the original graph.
use super::*;
#[cfg(test)]
mod replay;

impl Graph {
    pub(in super::super::super) fn split_bindings(
        &self,
        bindings: &HashMap<String, Id>,
    ) -> Option<HashMap<Id, stored::ProjectionScheme>> {
        if bindings.len() < 2
            || self.elements.len() < 2
            || !self.shared.is_empty()
            || !self.weak_names.is_empty()
            || !self.operators.is_empty()
            || !self.displays.is_empty()
            || !self.variants.is_empty()
            || !self.lists.is_empty()
            || self.template.is_some()
            || self.families.is_some()
            || !self.defaults.is_empty()
            || !self.pure_rows.is_empty()
        {
            return None;
        }
        // Value and row IDs live in separate namespaces. Both directions
        // of a constraint are relevant to *sharing*, even for a one-way
        // subtype edge. Never give a shared output two fresh variables.
        let row = |i: Id| self.ports.len() + i;
        let mut adjacent = vec![Vec::new(); row(self.rows.len())];
        let mut link = |a: Id, b: Id| {
            if a != b {
                adjacent[a].push(b);
                adjacent[b].push(a);
            }
        };
        for (i, port) in self.ports.iter().enumerate() {
            link(i, self.value_root(i));
            for &j in &port.before {
                link(i, j);
            }
        }
        for (i, previous) in self.rows.iter().enumerate() {
            link(row(i), row(self.row_root(i)));
            for &j in previous {
                link(row(i), row(j));
            }
        }
        for (source, key, out) in &self.elements {
            let k = key.as_ref()?;
            if !self.leaf(*source)
                || !self.leaf(*out)
                || k.port != *source
                || k.declaration.as_ref()?.unary.is_none()
                || k.explicit
                || k.member.is_none()
                || !k.consumed.is_empty()
            {
                return None;
            }
            link(*source, *out);
            for &(_, r) in &k.rows {
                link(*source, row(r));
            }
        }
        let mut owners = vec![None; adjacent.len()];
        let mut parts = HashMap::new();
        let mut todo = Vec::new();
        for &binding in bindings.values() {
            if self.initializer == Some(binding) || parts.insert(binding, Vec::new()).is_some() {
                return None;
            }
            self.interface([binding], |p, _| {
                if self.leaf(p) {
                    todo.push(p);
                }
                if let Some(a) = self.ports[p].arrow {
                    todo.push(row(a.latent));
                }
            });
            while let Some(i) = todo.pop() {
                match owners[i] {
                    Some(other) if other == binding => continue,
                    Some(_) => return None,
                    None => owners[i] = Some(binding),
                }
                todo.extend_from_slice(&adjacent[i]);
            }
        }
        for (index, &(source, _, _)) in self.elements.iter().enumerate() {
            parts.get_mut(&owners[source]?)?.push(index);
        }

        let mut split = HashMap::with_capacity(parts.len());
        for (binding, indices) in parts {
            let mut groups = Vec::new();
            let scheme = self.generalize_slice(binding, Some(&mut groups), Some(&indices))?;
            // The RHS is evaluated once. Convert back to its original
            // request numbers before projecting the actual bound closure.
            for index in groups.iter_mut().flatten() {
                *index = indices[*index];
            }
            split.insert(binding, (scheme, groups));
        }
        #[cfg(test)]
        stored::replay::audit(|out| self.record_cut(&split, &owners, out));
        Some(split)
    }
}
