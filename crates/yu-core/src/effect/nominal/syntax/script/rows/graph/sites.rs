//! Source locations belong to the graph that collected them. Many
//! components never need a snapshot. Only promote their tables to
//! shared storage when taking one, and detach on the next write.
use super::{Graph, Rc};
use std::ops::Deref;

#[derive(Clone)]
pub(super) enum SiteTable<T> {
    Local(T),
    Shared(Rc<T>),
}

impl Graph {
    pub(in super::super) fn snapshot(&mut self) -> Self {
        self.origins.share();
        self.dispatch.share();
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
    pub(super) fn edit(&mut self) -> &mut T {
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
