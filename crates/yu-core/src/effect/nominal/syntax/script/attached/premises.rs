//! §6.3. Open the dependencies of generic methods before publishing
//! the prerequisites shared by all members of one dictionary.
use super::*;
use conditions::{merge, normalize};
use std::collections::VecDeque;
#[cfg(test)]
mod replay;

// A nested call names its dictionary by ordinary inputs. Only arguments
// which are themselves admissible §6.3 inputs can be propagated. The
// final method check verifies all remaining evidence, including aliases.
pub(in super::super) struct Dependency {
    pub id: usize,
    pub key: (u64, InputKey),
    pub arguments: Vec<Option<PremiseKey>>,
}

impl Dependency {
    fn lift(&self, need: &Need) -> Option<Need> {
        let PremiseKey::Parameter(param) = self.arguments[need.param]? else {
            return None;
        };
        let key = match need.key {
            PremiseKey::Unary | PremiseKey::Fixed(_) | PremiseKey::Nominal(_) => need.key,
            PremiseKey::Parameter(i) => self.arguments[i]?,
        };
        if key == PremiseKey::Parameter(param) {
            return None;
        }
        Some(Need {
            param,
            key,
            ..need.clone()
        })
    }
}

// The projection graph outlives individual calls. Snapshot the layouts
// after registration and refresh them if inferred premises changed.
impl Catalog {
    pub(in super::super) fn index_outputs(&mut self) {
        if self.bodies.iter().any(|b| {
            matches!(b.output, Output::Nominal(_))
                || b.needs
                    .iter()
                    .any(|n| matches!(n.upper, Some(Upper::Nominal(_))))
        }) {
            self.outputs = Some(Rc::new(
                self.layouts
                    .iter()
                    .filter(|(_, layout)| layout.arity == 0)
                    .map(|(name, layout)| (layout.id, (name.as_str().into(), layout.clone())))
                    .collect(),
            ));
        }
    }
}

// Collect all members before publishing any new dictionary. Every
// member is checked again with the shared conjunction as its context.
impl Driver<'_> {
    pub(in super::super) fn infer_impl_premises(&mut self) -> Check<()> {
        // Struct declarations follow role headers. Resolve a nominal
        // argument only after the complete set of declarations is known.
        for role in self.attached.roles.values() {
            for contract in role.methods.values() {
                if let Some(cmd) = &contract.wrapper {
                    let (name, ty) = (&cmd.name, &cmd.site);
                    let layout = self
                        .attached
                        .layouts
                        .get(name)
                        .ok_or_else(|| error(ty, Cause::Unknown(name.clone())))?;
                    if layout.arity != cmd.arity {
                        return Err(error(ty, Cause::Arity));
                    }
                    if (layout.fields.is_none() && layout.list_slots.is_empty())
                        || layout.in_list(cmd.key)
                        || layout.parameters[cmd.key].len() != 1
                    {
                        return Err(unsupported(ty));
                    }
                }
            }
        }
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
                for token in bindings::free_references(self.link, &body.expr) {
                    if token.text() != body.receiver
                        && token.text() != body.argument
                        && body.second.as_deref() != Some(token.text())
                        && let Some(f) = self
                            .read_dependency(None, &token)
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
            for (_, value) in self.declaration_reads(&f) {
                if let Some(child) = value.and_then(Data::row_definition)
                    && child.inferred.get().is_none()
                    && seen.insert(Rc::as_ptr(child))
                {
                    helpers.push(child.clone());
                }
            }
        }
        let preview = self.preview_helpers(&helpers)?;
        let indices: HashMap<_, _> = groups
            .iter()
            .enumerate()
            .map(|(i, (_, owner, key))| ((self.attached.layouts[owner].id, *key), i))
            .collect();
        let mut callers: Vec<Vec<(usize, Dependency)>> =
            (0..groups.len()).map(|_| Vec::new()).collect();
        let mut pending = VecDeque::new();
        let mut updates = Vec::new();
        #[cfg(test)]
        let mut observations = replay::active().then(Vec::new);
        for (i, (ids, _, _)) in groups.iter().enumerate() {
            let mut needs = self.attached.bodies[ids[0]].needs.to_vec();
            // A where clause may precede scalar instances of its role.
            // Freeze their table after collecting every declaration.
            for need in &mut needs {
                if need.key == PremiseKey::Unary {
                    need.role = self.attached.roles[&need.role.name].signature.clone();
                }
            }
            let mut dependencies = Vec::new();
            #[cfg(test)]
            let mut direct = observations.as_ref().map(|_| replay::Direct::new(&needs));
            for &id in ids {
                let body = &self.attached.bodies[id];
                let found = self.method_premises(body, &preview, &mut dependencies)?;
                #[cfg(test)]
                if let Some(trace) = &mut direct {
                    trace.member(&found);
                }
                for need in found {
                    merge(&mut needs, need, &body.expr)?;
                }
            }
            #[cfg(test)]
            if let (Some(traces), Some(trace)) = (&mut observations, direct)
                && dependencies
                    .iter()
                    .all(|edge| !indices.contains_key(&(edge.id, edge.key)))
            {
                traces.push((i, trace));
            }
            for edge in dependencies {
                if let Some(&child) = indices.get(&(edge.id, edge.key)) {
                    callers[child].push((i, edge));
                }
            }
            let site = &self.attached.bodies[ids[0]].expr;
            normalize(&mut needs).ok_or_else(|| mismatch(site))?;
            if !needs.is_empty() {
                pending.push_back(i);
            }
            updates.push(needs);
        }
        drop(preview);
        #[cfg(test)]
        let mut propagation = replay::Worklist::capture(&callers, &updates);

        // One fact per role and pair of columns. A change adds one
        // such fact or narrows a finite scalar or operation ceiling.
        // Only direct callers of a changed dictionary are revisited.
        while let Some(child) = pending.pop_front() {
            // A relation between outputs cannot be split into separate
            // ceilings. Such equations still require explicit evidence
            // in the caller (§6.3), checked with its named variables.
            if updates[child].iter().enumerate().any(|(i, need)| {
                need.group != i
                    || need
                        .rows
                        .iter()
                        .enumerate()
                        .any(|(k, row)| *row != Row::Child(i, k))
            }) {
                continue;
            }
            for (parent, edge) in &callers[child] {
                let site = &self.attached.bodies[groups[*parent].0[0]].expr;
                let mut next = updates[*parent].clone();
                for need in updates[child].iter().filter_map(|n| edge.lift(n)) {
                    merge(&mut next, need, site)?;
                }
                normalize(&mut next).ok_or_else(|| mismatch(site))?;
                #[cfg(test)]
                if let Some(trace) = &mut propagation {
                    trace.step(
                        child,
                        &callers[child],
                        edge,
                        &updates[child],
                        &updates[*parent],
                        &next,
                    );
                }
                if next != updates[*parent] {
                    updates[*parent] = next;
                    pending.push_back(*parent);
                }
            }
        }

        let mut changed = false;
        #[cfg(test)]
        let observed_groups =
            (observations.is_some() || propagation.is_some()).then(|| groups.clone());
        for ((ids, owner, key), needs) in groups.into_iter().zip(updates) {
            if needs == self.attached.bodies[ids[0]].needs.as_ref() {
                continue;
            }
            let needs = Arc::<[Need]>::from(needs);
            let layout = self.attached.layouts.get_mut(&owner).unwrap();
            let rule = Arc::make_mut(layout)
                .entries
                .get_mut(&key)
                .unwrap()
                .as_mut()
                .unwrap();
            changed = true;
            rule.needs = needs.clone();
            for id in ids {
                Rc::get_mut(&mut self.attached.bodies[id])
                    .expect("before method checking")
                    .needs = needs.clone();
            }
        }
        if changed {
            self.attached.index_outputs();
        }
        #[cfg(test)]
        if let (Some(trace), Some(groups)) = (propagation, &observed_groups) {
            trace.published(groups.iter().map(|(_, owner, key)| {
                self.attached.layouts[owner].entries[key]
                    .as_ref()
                    .expect("a group has an impl")
                    .needs
                    .as_ref()
            }));
        }
        #[cfg(test)]
        if let (Some(traces), Some(groups)) = (observations, observed_groups) {
            for (i, direct) in traces {
                let (ids, owner, key) = &groups[i];
                let table = &self.attached.layouts[owner].entries[key]
                    .as_ref()
                    .expect("a group has an impl")
                    .needs;
                direct.published(
                    table,
                    ids.iter()
                        .map(|&id| self.attached.bodies[id].needs.as_ref()),
                );
            }
        }
        Ok(())
    }
}
