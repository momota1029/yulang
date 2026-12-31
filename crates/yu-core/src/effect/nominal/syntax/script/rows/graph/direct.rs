//! DirectArrow.emit_iff, DirectStages.recover. A directly consumed
//! declaration has an interface but no variable in the value solver.
use super::*;

#[derive(Clone, Copy)]
pub(in super::super) enum CallTarget {
    Value(Id),
    // Index in the append-only stages of this graph, never a value ID.
    Direct(usize),
}

impl From<Id> for CallTarget {
    fn from(i: Id) -> Self {
        Self::Value(i)
    }
}

impl CallTarget {
    pub(in super::super) fn value(self) -> Option<Id> {
        match self {
            Self::Value(i) => Some(i),
            Self::Direct(_) => None,
        }
    }

    pub(in super::super) fn arrow(self, g: &Graph) -> Option<Arrow> {
        match self {
            Self::Value(i) => g.arrow_at(i),
            Self::Direct(i) => Some(g.direct.stages[i].1),
        }
    }

    pub(in super::super) fn callable(self, g: &mut Graph) -> Arrow {
        match self {
            Self::Value(i) => g.callable(i),
            Self::Direct(i) => g.direct.stages[i].1,
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct Direct {
    // Number of real ports at the point of each omitted declaration.
    pub(super) stages: ports::Ports<(Id, Arrow)>,
    // Only created if a shifted key actually reaches a collection whose
    // traversal order controls a shared structural search budget.
    order: Option<Rc<Order>>,
}

#[derive(Clone, Default)]
struct Order {
    lists: Option<PortMap<Id>>,
    joins: Option<PortSet>,
}

impl Direct {
    // After unification both maps contain the same representatives.
    // Visit the old layout for any order-sensitive side effects.
    pub(super) fn centers<'a>(
        &'a mut self,
        physical: &'a mut PortMap<Id>,
        mut root: impl FnMut(Id) -> Id,
    ) -> &'a mut PortMap<Id> {
        if let Some(old) = self.order.as_mut()
            && old.lists.is_some()
        {
            let old = Rc::make_mut(old).lists.as_mut().unwrap();
            for item in physical.values_mut() {
                *item = root(*item);
            }
            old
        } else {
            physical
        }
    }
}

impl Graph {
    pub(in super::super) fn direct_stage(&mut self, a: Arrow) -> CallTarget {
        #[cfg(test)]
        tests::ELIDED.set(tests::ELIDED.get() + 1);
        self.ports[a.input].sequence.mark_domain();
        let index = self.direct.stages.len();
        self.direct.stages.push((self.ports.len(), a));
        CallTarget::Direct(index)
    }

    pub(super) fn has_direct(&self) -> bool {
        !self.direct.stages.is_empty()
    }

    pub(super) fn logical_id(&self, port: Id) -> Id {
        port + self.direct.stages.partition_point(|&(i, _)| i <= port)
    }

    pub(super) fn structural_budget(&self) -> usize {
        let n = self.ports.len().saturating_add(self.direct.stages.len());
        TREE_LIMIT.saturating_add(n.saturating_mul(4))
    }

    // Declaration order is different from port order when an arrow is
    // materialized later. At equal offsets emit all direct stages first.
    pub(super) fn all_arrows(&self) -> impl Iterator<Item = Arrow> {
        let mut extra = self.direct.stages.iter().peekable();
        let mut live = self.ports.iter().enumerate();
        std::iter::from_fn(move || {
            loop {
                if let Some(&&(i, a)) = extra.peek()
                    && i == self.ports.len() - live.len()
                {
                    extra.next();
                    return Some(a);
                }
                let (_, p) = live.next()?;
                if let Some(a) = p.arrow_in(&self.arrows) {
                    return Some(a);
                }
            }
        })
    }

    // Copy the common prefix before the first shifted insertion. Subsequent
    // inserts use the original keys, retaining the original hash table walk.
    fn original_lists(&mut self, id: Id) -> Option<(&mut PortMap<Id>, Id)> {
        if !self.has_direct() {
            return None;
        }
        let key = self.logical_id(id);
        if key == id && self.direct.order.as_ref().is_none_or(|o| o.lists.is_none()) {
            return None;
        }
        let mirror = Rc::make_mut(self.direct.order.get_or_insert_default())
            .lists
            .get_or_insert_with(|| self.lists.clone());
        Some((mirror, key))
    }

    pub(super) fn insert_list(&mut self, id: Id, item: Id) {
        if let Some((lists, key)) = self.original_lists(id) {
            lists.insert(key, item);
        }
        self.lists.insert(id, item);
    }

    pub(super) fn list_or_insert(&mut self, id: Id, item: Id) -> Id {
        if let Some((lists, key)) = self.original_lists(id) {
            lists.entry(key).or_insert(item);
        }
        *self.lists.entry(id).or_insert(item)
    }

    pub(super) fn ordered_items(&self) -> impl Iterator<Item = &Id> {
        self.direct
            .order
            .as_ref()
            .and_then(|o| o.lists.as_ref())
            .unwrap_or(&self.lists)
            .values()
    }

    pub(super) fn insert_join(&mut self, id: Id) {
        if self.has_direct() {
            let key = self.logical_id(id);
            if key != id
                || self
                    .direct
                    .order
                    .as_ref()
                    .is_some_and(|o| o.joins.is_some())
            {
                Rc::make_mut(self.direct.order.get_or_insert_default())
                    .joins
                    .get_or_insert_with(|| self.covariant_joins.clone())
                    .insert(key);
            }
        }
        self.covariant_joins.insert(id);
    }

    pub(super) fn ordered_joins(&self) -> impl Iterator<Item = Id> {
        let old = self.direct.order.as_ref().and_then(|o| o.joins.as_ref());
        old.unwrap_or(&self.covariant_joins)
            .iter()
            .map(move |&key| {
                if old.is_none() {
                    return key;
                }
                // A hole with index k occupied logical position anchor + k.
                let gaps = &self.direct.stages;
                let mut lo = 0;
                let mut hi = gaps.len();
                while lo < hi {
                    let k = lo + (hi - lo) / 2;
                    if gaps[k].0 + k < key {
                        lo = k + 1;
                    } else {
                        hi = k;
                    }
                }
                key - lo
            })
    }
}

#[cfg(test)]
mod tests;
