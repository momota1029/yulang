//! Reuse the type of a value prefix in one linked script. Keys own the
//! original interfaces so their addresses cannot be recycled. Never cache
//! the elaborated value, an open instance or a source-dependent call plan.
use super::*;
use crate::inference::Instantiation;

#[derive(PartialEq, Eq, Hash)]
enum Input {
    Global(Identity<Scheme>),
    Constant(Box<constant::Constant>),
}

#[derive(PartialEq, Eq, Hash)]
pub(super) struct PrefixKey {
    positional_call: bool,
    inputs: Vec<Input>,
}

impl PrefixKey {
    fn has_constant(&self) -> bool {
        self.inputs
            .iter()
            .any(|input| matches!(input, Input::Constant(_)))
    }
}

pub(in super::super) struct Prefix {
    name: String,
    key: PrefixKey,
    tail: Option<Node>,
    producers: smallvec::SmallVec<[Node; 1]>,
}

pub(super) struct CachedPrefix {
    scheme: Arc<Scheme>,
    // Only closed layouts of the same literal producers in this driver.
    replies: Box<[(usize, lists::RowShape)]>,
    // A solved positional call may have recorded that no {} is inserted.
    keep_positional: bool,
}

impl Driver<'_> {
    pub(in super::super) fn value_prefix(
        &self,
        item: &Node,
        position: Option<usize>,
        root: &Node,
    ) -> Option<Prefix> {
        if item.kind() != K::BindingStatement || root.kind() != K::OperatorChain {
            return None;
        }
        let mut parts = root.children();
        let head = parts.next()?;
        let first = parts.next()?;
        if !matches!(first.kind(), K::MlArgument | K::CallTail) {
            return None;
        }
        let link = self.link?;
        let slot = position?;
        let at = link.at(slot);
        let pattern = single(&item.first_child()?).ok()?;
        let binder = single(&pattern).ok()?;
        if binder.kind() != K::IdentifierPattern {
            return None;
        }
        let name = plain_identifier(&binder)?;
        if name == "_" {
            return None;
        }

        let input = |node: &Node, callee: bool| {
            if node.kind() != K::IdentifierExpression {
                return None;
            }
            let id = plain_identifier(node)?;
            if matches!(id, "true" | "false")
                || link.local_structure(position, id, node).ok()?.is_some()
            {
                return None;
            }
            let (value, key) = self.global_entry(position, id, node).ok()??;
            match value {
                Data::Function(_) => {}
                Data::Restricted(group, _)
                    if !callee && self.weak.mode(*group) == Instantiation::Fresh => {}
                _ => return None,
            }
            let s = key
                .and_then(|k| self.stored.values.get(k))
                .or_else(|| self.stored.binding(value))
                .or_else(|| value.row_definition()?.inferred.get())?;
            (s.stored.is_none()
                && s.captures.is_none()
                && s.orders.is_empty()
                && s.arithmetic.is_empty())
            .then(|| (Identity(s.clone()), value))
        };
        let (callee, value) = input(&head, true)?;
        let prefix = self.remaining_prefix(value)?;
        let mut ids = vec![Input::Global(callee)];
        let mut producers = smallvec::SmallVec::new();
        let mut argument = |mut arg: Node| {
            if arg.kind() == K::OperatorChain {
                arg = single(&arg).ok()?;
            }
            let key = if arg.kind() == K::IdentifierExpression
                && !matches!(plain_identifier(&arg)?, "true" | "false")
            {
                Input::Global(input(&arg, false)?.0)
            } else {
                let (input, producer) = constant::Constant::read(self, slot, arg)?;
                producers.extend(producer);
                Input::Constant(Box::new(input))
            };
            ids.push(key);
            Some(())
        };
        let tail = if first.kind() == K::CallTail {
            // Only one positional call. A named argument has two children,
            // and an empty call supplies unit rather than zero values.
            if parts.next().is_some()
                || first.first_child().is_none()
                || value.optional_head()
                || self.decisions.call_plans.contains_key(&first)
            {
                return None;
            }
            for arg in first.children() {
                argument(arg)?;
            }
            Some(first)
        } else {
            for part in std::iter::once(first).chain(parts) {
                if part.kind() != K::MlArgument {
                    return None;
                }
                argument(single(&part).ok()?)?;
            }
            None
        };
        // Each argument is a global function value or a closed value. This
        // is Values::apply with no captured computations or named arguments.
        let mode = prefix.application(ids.len() - 1, true);
        debug_assert_eq!(mode, self.application_mode(&Env::at(position), root));
        (mode == Instantiation::Fresh).then(|| Prefix {
            name: at.binding_key(name),
            key: PrefixKey {
                positional_call: tail.is_some(),
                inputs: ids,
            },
            tail,
            producers,
        })
    }

    pub(in super::super) fn reuse_prefix(&mut self, item: &Node, prefix: &Prefix) -> bool {
        let Some(cached) = self.stored.prefixes.get(&prefix.key) else {
            return false;
        };
        // Rebuild the decision at this call's own site. The cache never
        // retains a syntax node from a preceding use.
        if cached
            .replies
            .iter()
            .any(|(i, _)| *i >= prefix.producers.len())
        {
            return false;
        }
        if cached.keep_positional {
            let Some(tail) = &prefix.tail else {
                return false;
            };
            self.decisions.call_plans.insert(tail.clone(), false);
        }
        for (i, shape) in &cached.replies {
            self.decisions.column_plans.insert(
                prefix.producers[*i].clone(),
                ColumnPlan::Fixed(shape.clone()),
            );
        }
        #[cfg(test)]
        if prefix.key.has_constant() {
            self.stored.constant_hits += 1;
        }
        self.stored.pending = Some((
            item.clone(),
            vec![prefix.name.clone()],
            cached.scheme.clone(),
        ));
        true
    }
}

impl Store {
    pub(in super::super) fn remember_prefix(&mut self, item: &Node, prefix: Prefix, graph: &Graph) {
        if let Some((site, names, s)) = &mut self.pending
            && let [binder] = names.as_slice()
            && site == item
            && binder == &prefix.name
            && s.captures.is_none()
            && s.stored.is_none()
            && let Some(replies) = graph.prefix_replies(&prefix)
        {
            let keep_positional = match graph.plans.as_slice() {
                [] => false,
                [(site, false)] if Some(site) == prefix.tail.as_ref() => true,
                _ => return,
            };
            // A literal may only bypass a solve if the result carries
            // no source-local ports, origins or pending decisions.
            if prefix.key.has_constant() && !intern(&mut self.interfaces, s) {
                return;
            }
            self.prefixes.insert(
                prefix.key,
                CachedPrefix {
                    scheme: s.clone(),
                    replies,
                    keep_positional,
                },
            );
        }
    }
}

impl Graph {
    fn prefix_replies(&self, prefix: &Prefix) -> Option<Box<[(usize, lists::RowShape)]>> {
        if !(self.shared.is_empty()
            && self.float_cells.is_empty()
            && self.reference_centers.is_empty()
            && self.column_sites.is_empty()
            && self.operator_sites.is_empty()
            && self.field_checks.is_empty()
            && self.reference_checks.is_empty()
            && self.enum_lists.is_empty()
            && self.list_constructions.is_empty()
            && self.top_lists.is_empty()
            && self.top_cells.is_empty()
            && !self.has_construction_plans()
            && self.binding_arrows.is_empty()
            && self.local_groups.is_empty()
            && self.methods.is_empty()
            && self.display_sites.is_empty()
            && self.keyed_sites.is_empty()
            && self.operand_sites.is_empty()
            && self.record_callbacks.is_empty()
            && self.receiver_sites.is_empty()
            && self.settled_buffers.is_empty()
            && self.buffered.is_empty())
        {
            return None;
        }
        // The prefix is positional. Decline an out-of-order site in one pass.
        let mut producers = prefix.producers.iter().enumerate();
        self.column_plans
            .iter()
            .map(|(site, plan)| {
                let ColumnPlan::Fixed(shape) = plan else {
                    return None;
                };
                let (index, _) = producers.find(|(_, n)| *n == site)?;
                Some((index, shape.clone()))
            })
            .collect()
    }
}
