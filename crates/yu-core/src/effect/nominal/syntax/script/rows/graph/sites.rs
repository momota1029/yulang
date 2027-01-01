//! Source locations and boundaries belong to their collecting graph. Many
//! components never need a snapshot. Only promote their tables to
//! shared storage when taking one, and detach on the next write.
use super::{Graph, Rc};
use std::ops::Deref;

#[derive(Clone)]
pub(in super::super) enum SiteTable<T> {
    Local(T),
    Shared(Rc<T>),
}

impl Graph {
    // The collector and the published solution own occurrence plans,
    // deferred source work and exported use sites. Neither the solver
    // nor a receiver decision reads those outputs. Keep the original
    // producers, field demands, rows and diagnostic origins in the probe.
    pub(in super::super) fn decision_probe(&mut self) -> Self {
        macro_rules! without_outputs {
            ($($field:ident),+ $(,)?) => {{
                $(let $field = std::mem::take(&mut self.$field);)+
                let mut probe = self.probe();
                $(self.$field = $field;)+
                probe.decision_only = true;
                probe
            }};
        }
        without_outputs!(
            pending_infix,
            field_uses,
            source_closures,
            column_sites,
            column_plans,
            inner_calls,
            inner_representations,
            inner_fixed_roles,
            local_numbers,
            lambda_slots,
            local_groups,
            local_result_plans,
            result_calls,
            plans,
            methods,
            display_sites,
            keyed_sites,
            operand_sites,
            callback_inputs,
            receiver_sites,
            list_cases,
            demands,
        )
    }

    pub(in super::super) fn snapshot(&mut self) -> Self {
        self.ports.enable_reuse();
        if self.has_direct() {
            self.direct.stages.enable_reuse();
        }
        if !self.pending.is_empty() || !self.before.is_empty() {
            self.before.enable_reuse();
        }
        if !self.arrows.is_empty() {
            self.arrows.enable_reuse();
        }
        self.rows.enable_reuse();
        if !self.opened_products.is_empty() {
            self.opened_products.share();
        }
        if !self.operations.is_empty() {
            self.operations.share();
        }
        self.origins.share();
        self.dispatch.share();
        if !self.operator_sites.is_empty() {
            self.operator_sites.share();
        }
        if !self.parameters.is_empty() {
            self.parameters.share();
        }
        if !self.handled.is_empty() {
            self.handled.share();
        }
        self.clone()
    }
}

impl<T: Default> SiteTable<T> {
    pub(super) fn share(&mut self) {
        if let Self::Local(sites) = self {
            *self = Self::Shared(Rc::new(std::mem::take(sites)));
        }
    }
}

impl<T: Clone> SiteTable<T> {
    pub(in super::super) fn edit(&mut self) -> &mut T {
        match self {
            Self::Local(sites) => sites,
            Self::Shared(sites) => Rc::make_mut(sites),
        }
    }
}

impl<T: Default> Default for SiteTable<T> {
    fn default() -> Self {
        Self::Local(T::default())
    }
}

impl<T> Deref for SiteTable<T> {
    type Target = T;

    fn deref(&self) -> &T {
        match self {
            Self::Local(sites) => sites,
            Self::Shared(sites) => sites,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Graph, Infix};

    #[test]
    fn speculative_writes_do_not_change_the_open_graph_or_an_earlier_cut() {
        let mut live = Graph::default();
        let (x, y, a, b) = (live.port(), live.port(), live.row(), live.row());
        let f = live.arrow(x, y, a);
        live.instantiated(f);
        let site = live.arithmetic(x, y, Infix::Add, 7).unwrap();
        let row = live.residual(a, vec![(1, 2)], b);
        let cut = live.snapshot();
        let mut probe = live.probe();
        assert!(probe.operators.is_empty());
        assert_eq!(cut.operators.len(), 1);
        assert_eq!(live.operators.len(), 1);
        assert!(std::ptr::eq(&*live.parameters, &*probe.parameters));
        assert!(std::ptr::eq(&*live.handled, &*probe.handled));
        assert!(std::ptr::eq(&*live.operator_sites, &*probe.operator_sites));

        probe.instantiated(f);
        probe.handled.edit().get_mut(&row).unwrap().push((3, 4));
        probe.operator_sites.edit().remove(&site).unwrap();
        live.handled.edit().get_mut(&row).unwrap().push((5, 6));
        assert_eq!(live.parameters.len(), 1);
        assert_eq!(probe.parameters.len(), 2);
        assert_eq!(cut.handled[&row], [(1, 2)]);
        assert_eq!(probe.handled[&row], [(1, 2), (3, 4)]);
        assert_eq!(live.handled[&row], [(1, 2), (5, 6)]);
        assert_eq!(live.operator_sites[&site].len(), 1);
        assert_eq!(cut.operator_sites[&site].len(), 1);
    }

    #[test]
    fn decision_probe_keeps_failures_and_leaves_source_work_on_the_collector() {
        use super::super::{Base, Bound, FieldUses};
        let mut live = Graph::default();
        let i = live.literal(Bound::scalar(Base::Int));
        let j = live.port();
        live.flow(i, j);
        live.require(j, Bound::scalar(Base::Str));
        live.field_uses.insert(
            i,
            FieldUses {
                projection: 3,
                reads: vec![j],
            },
        );
        let mut full = live.probe();
        let mut selection = live.decision_probe();
        assert!(selection.decision_only);
        assert!(!live.decision_only && !full.decision_only);
        assert_eq!(live.field_uses[&i].reads, [j]);
        assert_eq!(full.field_uses[&i].reads, [j]);
        assert!(selection.field_uses.is_empty());
        assert!(std::ptr::eq(&*live.origins, &*selection.origins));
        assert!(std::ptr::eq(&*live.dispatch, &*selection.dispatch));
        assert_eq!(selection.solve(), Some(false));
        assert_eq!(full.solve(), Some(false));
        assert_eq!(selection.ports[i].upper, full.ports[i].upper);
        assert_eq!(live.ports[i].upper, None);
    }
}
