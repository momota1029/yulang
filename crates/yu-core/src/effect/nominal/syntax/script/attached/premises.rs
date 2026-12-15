//! §6.3. Open the dependencies of generic methods before publishing
//! the prerequisites shared by all members of one dictionary.
use super::*;
use conditions::{merge, normalize};

// Collect all members before publishing any new dictionary. Every
// member is checked again with the shared conjunction as its context.
impl Driver<'_> {
    pub(in super::super) fn infer_impl_premises(&mut self) -> Check<()> {
        let mut groups = Vec::new();
        for (owner, layout) in &self.attached.layouts {
            if layout.arity == 0 {
                continue;
            }
            for (&key, rule) in &layout.entries {
                let Some(rule) = rule else {
                    continue;
                };
                let mut ids: Vec<_> = rule
                    .bodies
                    .values()
                    .filter_map(|plan| match plan {
                        Method::Computed(id) => Some(*id),
                        Method::Field(_) => None,
                    })
                    .collect();
                ids.sort_unstable();
                if !ids.is_empty() {
                    groups.push((ids, owner.clone(), key));
                }
            }
        }
        if groups.is_empty() {
            return Ok(());
        }
        groups.sort_unstable_by_key(|g| g.0[0]);
        // A helper used by a member contributes its ordinary open
        // scheme. Follow its declaration edges before opening it.
        let mut seen = HashSet::new();
        let mut helpers = Vec::new();
        for (ids, _, _) in &groups {
            for &id in ids {
                let body = &self.attached.bodies[id];
                for token in bindings::free_references(&body.expr) {
                    if token.text() != body.receiver
                        && token.text() != body.argument
                        && let Some(f) = self
                            .dependency_at(None, &token)
                            .and_then(Data::row_definition)
                        && f.inferred.get().is_none()
                        && seen.insert(Rc::as_ptr(f))
                    {
                        helpers.push(f.clone());
                    }
                }
            }
        }
        let mut cursor = 0;
        while cursor < helpers.len() {
            let f = helpers[cursor].clone();
            cursor += 1;
            for token in &f.references {
                if let Some(child) = self.dependency(&f, token).and_then(Data::row_definition)
                    && child.inferred.get().is_none()
                    && seen.insert(Rc::as_ptr(child))
                {
                    helpers.push(child.clone());
                }
            }
        }
        let preview = self.preview_helpers(&helpers)?;
        let mut updates = Vec::new();
        for (ids, owner, key) in groups {
            let mut needs = self.attached.bodies[ids[0]].needs.to_vec();
            let mut changed = false;
            for &id in &ids {
                let body = &self.attached.bodies[id];
                for need in self.method_premises(body, &preview)? {
                    changed = true;
                    merge(&mut needs, need, &body.expr)?;
                }
            }
            if changed {
                let site = &self.attached.bodies[ids[0]].expr;
                normalize(&mut needs).ok_or_else(|| mismatch(site))?;
                updates.push((ids, owner, key, Arc::<[Need]>::from(needs)));
            }
        }
        drop(preview);
        for (ids, owner, key, needs) in updates {
            let layout = self.attached.layouts.get_mut(&owner).unwrap();
            let rule = Arc::make_mut(layout)
                .entries
                .get_mut(&key)
                .unwrap()
                .as_mut()
                .unwrap();
            rule.needs = needs.clone();
            for id in ids {
                Rc::get_mut(&mut self.attached.bodies[id])
                    .expect("before method checking")
                    .needs = needs.clone();
            }
        }
        Ok(())
    }
}
