//! Reuse the type of a value prefix in one linked script. Keys own the
//! original interfaces so their addresses cannot be recycled. Never cache
//! the elaborated value, an open instance or a source-dependent call plan.
use super::*;
use crate::inference::Instantiation;
use std::hash::{Hash, Hasher};

struct Input(Arc<Scheme>);

impl PartialEq for Input {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Input {}

impl Hash for Input {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Arc::as_ptr(&self.0).hash(state);
    }
}

#[derive(PartialEq, Eq, Hash)]
pub(in super::super) struct Prefix(Vec<Input>);

impl Driver<'_> {
    pub(in super::super) fn value_prefix(
        &self,
        item: &Node,
        position: Option<usize>,
        root: &Node,
    ) -> Option<(String, Prefix)> {
        if item.kind() != K::BindingStatement || root.kind() != K::OperatorChain {
            return None;
        }
        let mut parts = root.children();
        let head = parts.next()?;
        let first = parts.next()?;
        if first.kind() != K::MlArgument {
            return None;
        }
        let link = self.link?;
        let at = link.at(position?);
        let pattern = single(&item.first_child()?).ok()?;
        let binder = single(&pattern).ok()?;
        if binder.kind() != K::IdentifierPattern
            || !tokens(&binder).map(|t| t.kind()).eq([K::Identifier])
        {
            return None;
        }
        let name = identifier(&binder).ok()?;
        if name == "_" {
            return None;
        }

        let input = |node: &Node, callee: bool| {
            if node.kind() != K::IdentifierExpression
                || !tokens(node).map(|t| t.kind()).eq([K::Identifier])
            {
                return None;
            }
            let id = identifier(node).ok()?;
            if matches!(id.as_str(), "true" | "false")
                || link.local_structure(position, &id, node).ok()?.is_some()
            {
                return None;
            }
            let (value, key) = self.global_entry(position, &id, node).ok()??;
            match value {
                Data::Function(_) => {}
                Data::Restricted(group, _)
                    if !callee && self.weak.mode(*group) == Instantiation::Fresh => {}
                _ => return None,
            }
            let s = key
                .as_ref()
                .and_then(|k| self.stored.values.get(k))
                .or_else(|| self.stored.binding(value))
                .or_else(|| value.row_definition()?.inferred.get())?;
            (s.stored.is_none() && s.captures.is_none() && s.arithmetic.is_empty())
                .then(|| Input(s.clone()))
        };
        let mut ids = vec![input(&head, true)?];
        for part in std::iter::once(first).chain(parts) {
            if part.kind() != K::MlArgument {
                return None;
            }
            let mut arg = single(&part).ok()?;
            if arg.kind() == K::OperatorChain {
                arg = single(&arg).ok()?;
            }
            ids.push(input(&arg, false)?);
        }
        (self.application_mode(&Env::at(position), root) == Instantiation::Fresh)
            .then(|| (at.binding_key(&name), Prefix(ids)))
    }
}

impl Store {
    pub(in super::super) fn reuse_prefix(&mut self, item: &Node, name: &str, key: &Prefix) -> bool {
        let Some(s) = self.prefixes.get(key) else {
            return false;
        };
        self.pending = Some((item.clone(), Some(name.to_owned()), s.clone()));
        true
    }

    pub(in super::super) fn remember_prefix(&mut self, item: &Node, name: String, key: Prefix) {
        if let Some((site, Some(binder), s)) = &self.pending
            && site == item
            && binder == &name
            && s.captures.is_none()
            && s.stored.is_none()
        {
            self.prefixes.insert(key, s.clone());
        }
    }
}

impl Graph {
    pub(in super::super) fn independent_prefix(&self) -> bool {
        self.shared.is_empty()
            && self.column_plans.is_empty()
            && self.reference_centers.is_empty()
            && self.operator_sites.is_empty()
            && self.field_checks.is_empty()
            && self.reference_checks.is_empty()
            && self.local_groups.is_empty()
            && self.plans.is_empty()
            && self.methods.is_empty()
            && self.display_sites.is_empty()
            && self.keyed_sites.is_empty()
            && self.settled_buffers.is_empty()
            && self.buffered.is_empty()
    }
}
