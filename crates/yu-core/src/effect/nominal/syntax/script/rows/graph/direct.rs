//! DirectArrow.emit_iff, DirectStages.recover. A directly consumed
//! declaration has an interface but no variable in the value solver.
use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(in super::super) enum CallTarget {
    Value(Id),
    // Index in the append-only stages of this graph, never a value ID.
    Direct(usize),
}

// A stage is outside the value solver. Its result may itself be a
// private declaration. Keep the two indices disjoint even during replay.
pub(in super::super) type Stage = Arrow<CallTarget>;

impl From<Arrow> for Stage {
    fn from(a: Arrow) -> Self {
        Self {
            input: a.input,
            output: a.output.into(),
            latent: a.latent,
        }
    }
}

impl Stage {
    pub(in super::super) fn ordinary(self) -> Arrow {
        Arrow {
            input: self.input,
            output: self.output.expect_value(),
            latent: self.latent,
        }
    }

    #[cfg(test)]
    pub(super) fn witness(self, g: &Graph) -> Arrow {
        Arrow {
            input: self.input,
            output: self.output.witness(g),
            latent: self.latent,
        }
    }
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

    pub(in super::super) fn expect_value(self) -> Id {
        self.value().expect("all direct arguments consumed")
    }

    #[cfg(test)]
    pub(super) fn witness(self, g: &Graph) -> Id {
        match self {
            Self::Value(i) => i,
            Self::Direct(i) => g.ports.len() + i,
        }
    }

    pub(in super::super) fn arrow(self, g: &Graph) -> Option<Stage> {
        match self {
            Self::Value(i) => g.arrow_at(i).map(Into::into),
            Self::Direct(i) => Some(g.direct.stages[i].1),
        }
    }

    pub(in super::super) fn callable(self, g: &mut Graph) -> Stage {
        match self {
            Self::Value(i) => g.callable(i).into(),
            Self::Direct(i) => g.direct.stages[i].1,
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct Direct {
    // Number of real ports at the point of each omitted declaration.
    pub(super) stages: ports::Ports<(Id, Stage)>,
    // A terminal wave omits one contiguous block of private tuple demands.
    projection: (Id, usize),
    // Multiple products can be elided at the same physical offset.
    // The second entry is cumulative, in expansion order.
    columns: Vec<(Id, usize)>,
}

impl Graph {
    pub(in super::super) fn direct_stage(&mut self, a: impl Into<Stage>) -> CallTarget {
        let a = a.into();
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

    pub(super) fn omit_columns(&mut self, width: usize) {
        let gaps = &mut self.direct.columns;
        let at = self.ports.len();
        let total = gaps.last().map_or(0, |&(_, n)| n) + width;
        if let Some((last, n)) = gaps.last_mut()
            && *last == at
        {
            *n = total;
        } else {
            gaps.push((at, total));
        }
    }

    pub(super) fn logical_id(&self, port: Id) -> Id {
        let gaps = &self.direct.columns;
        let skipped = gaps.partition_point(|&(i, _)| i <= port);
        let (start, count) = self.direct.projection;
        port + self.direct.stages.partition_point(|&(i, _)| i <= port)
            + if port >= start { count } else { 0 }
            + if skipped == 0 { 0 } else { gaps[skipped - 1].1 }
    }

    pub(super) fn has_projected_demands(&self) -> bool {
        self.direct.projection.1 != 0
    }

    pub(in super::super) fn reserve_projection_gap(&mut self, count: usize) {
        debug_assert_eq!(self.direct.projection.1, 0);
        self.direct.projection = (self.ports.len(), count);
    }

    pub(super) fn structural_budget(&self) -> usize {
        let n = self
            .ports
            .len()
            .saturating_add(self.direct.stages.len())
            .saturating_add(self.direct.projection.1)
            .saturating_add(self.direct.columns.last().map_or(0, |&(_, n)| n));
        TREE_LIMIT.saturating_add(n.saturating_mul(4))
    }

    // Declaration order is different from port order when an arrow is
    // materialized later. At equal offsets emit all direct stages first.
    pub(super) fn all_arrows(&self) -> impl Iterator<Item = Stage> {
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
                    return Some(a.into());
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
