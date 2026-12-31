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
                let (i, p) = live.next()?;
                if let Some(a) = p.arrow_in(i, &self.arrows, &self.wide_arrows) {
                    return Some(a);
                }
            }
        })
    }

    // SingleTable.Agree.insert and orInsert. Keep the exact history of
    // key operations, even if the item was already present.
    pub(super) fn insert_list(&mut self, id: Id, item: Id) {
        self.list_heads.insert(self.logical_id(id), id);
        self.ports[id].item = self.wide_items.store(id, item);
    }

    pub(super) fn list_or_insert(&mut self, id: Id, item: Id) -> Id {
        self.list_heads.entry(self.logical_id(id)).or_insert(id);
        if let Some(known) = self.list_center(id) {
            return known;
        }
        self.ports[id].item = self.wide_items.store(id, item);
        item
    }

    pub(super) fn ordered_items(&self) -> impl ExactSizeIterator<Item = Id> + '_ {
        self.list_heads
            .values()
            .map(|&i| self.list_center(i).unwrap())
    }

    pub(super) fn list_pairs(&self) -> impl ExactSizeIterator<Item = (Id, Id)> + Clone + '_ {
        self.list_heads
            .values()
            .map(|&i| (i, self.list_center(i).unwrap()))
    }

    pub(super) fn insert_join(&mut self, id: Id) {
        self.covariant_joins.insert(self.logical_id(id), id);
    }

    pub(super) fn ordered_joins(&self) -> impl Iterator<Item = Id> + '_ {
        self.covariant_joins.values().copied()
    }
}

#[cfg(test)]
mod tests;
