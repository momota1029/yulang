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
    pub(in super::super) fn snapshot(&mut self) -> Self {
        self.ports.enable_reuse();
        self.rows.enable_reuse();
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
    fn share(&mut self) {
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
}
