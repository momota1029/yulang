//! DelayedOrigins.defer. Keep the original item, environment and projection
//! index until a leaf can actually observe its origin. Each layout owns
//! its own table, even when mapper replies are shared across sites.
use super::*;
use std::cell::OnceCell;

#[derive(Clone, Copy)]
pub(super) struct Scope<'a> {
    pub(super) edges: &'a OnceCell<Projections>,
    pub(super) item: Option<Id>,
    pub(super) bindings: Option<&'a LexicalPorts>,
}

impl<'a> Scope<'a> {
    pub(super) fn expand(self, g: &Graph) -> Inputs<'a> {
        #[cfg(test)]
        tests::EXPANSIONS.update(|n| n + 1);
        let mut inputs = Inputs {
            edges: self.edges,
            leaves: PortMap::default(),
            projected: Vec::new(),
            seen: PortSet::default(),
        };
        if let Some(id) = self.item {
            inputs.add(g, id, Origin::Item, !g.leaf(id), 0);
        }
        if let Some(bindings) = self.bindings {
            for (name, &id) in bindings.iter() {
                inputs.add(g, id, Origin::Binding(name.to_owned()), false, 0);
            }
        }
        inputs
    }

    pub(super) fn defer(self, prepared: Option<Inputs<'_>>) -> Origins<'a> {
        match prepared {
            Some(inputs) => Origins::Ready(inputs.leaves),
            None => Origins::Deferred(self, OnceCell::new()),
        }
    }
}

pub(super) enum Origins<'a> {
    Ready(PortMap<Origin>),
    Deferred(Scope<'a>, OnceCell<PortMap<Origin>>),
}

impl Origins<'_> {
    fn ready(&self) -> Option<&PortMap<Origin>> {
        match self {
            Self::Ready(table) => Some(table),
            Self::Deferred(_, table) => table.get(),
        }
    }

    pub(super) fn get(&self, id: Id) -> Option<&Origin> {
        self.ready()?.get(&id)
    }

    pub(super) fn observe(&self, g: &Graph, id: Id, item: bool) -> (Bound, bool, Option<&Origin>) {
        let root = g.value_root(id);
        let mut structured = false;
        let mut source = None;
        let ready = self.ready();
        let lower = g.receiver_evidence(root, |from| {
            if !g.product_bounds.is_empty() {
                structured |= g.product_bounds.contains_key(&from);
            }
            if source.is_none() {
                source = ready.and_then(|table| table.get(&from));
            }
        });
        // A structured item may be forwarded even with a scalar bound.
        // Only the first demand can require a second walk. Use the very
        // same order as receiver_evidence, including on cycles.
        if (item && structured || lower == Bound::NEVER && g.ports[id].upper.is_none())
            && ready.is_none()
            && let Self::Deferred(scope, table) = self
        {
            let leaves = table.get_or_init(|| scope.expand(g).leaves);
            visit(
                root,
                |i| &g.before[i],
                |from| {
                    if source.is_none() {
                        source = leaves.get(&from);
                    }
                },
            );
        }
        (lower, structured, source)
    }
}

#[cfg(test)]
mod tests;
