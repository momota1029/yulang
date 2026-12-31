//! Opening.trace. A scheme uses distinct namespaces with sparse
//! original IDs. Do not allocate up to the greatest ID. A miss can
//! mutate the graph, so replay only pairs when building the index.
use super::{Id, graph::PortMap};
use arrayvec::ArrayVec;
use std::ops::Index;

pub(super) type Values = Names<8>;

pub(super) enum Names<const N: usize> {
    Few(ArrayVec<(Id, Id), N>),
    Many(PortMap<Id>),
}

impl<const N: usize> Default for Names<N> {
    fn default() -> Self {
        Self::Few(ArrayVec::new())
    }
}

impl<const N: usize> Names<N> {
    pub(super) fn get(&self, key: &Id) -> Option<&Id> {
        match self {
            Self::Few(pairs) => pairs.iter().find(|(i, _)| i == key).map(|(_, v)| v),
            Self::Many(map) => map.get(key),
        }
    }

    pub(super) fn insert(&mut self, key: Id, target: Id) {
        self.bind::<true>(key, || target);
    }

    #[inline]
    pub(super) fn intern(&mut self, key: Id, allocate: impl FnOnce() -> Id) -> Id {
        self.bind::<false>(key, allocate)
    }

    fn bind<const REPLACE: bool>(&mut self, key: Id, allocate: impl FnOnce() -> Id) -> Id {
        let pairs = match self {
            Self::Few(pairs) => pairs,
            Self::Many(map) => {
                if REPLACE {
                    let target = allocate();
                    map.insert(key, target);
                    return target;
                }
                return *map.entry(key).or_insert_with(allocate);
            }
        };
        if let Some((_, target)) = pairs.iter_mut().find(|(i, _)| *i == key) {
            if REPLACE {
                *target = allocate();
            }
            return *target;
        }
        let target = allocate();
        if !pairs.is_full() {
            pairs.push((key, target));
        } else {
            let mut map = PortMap::with_capacity_and_hasher(N + 1, Default::default());
            map.extend(pairs.iter().rev().copied());
            map.insert(key, target);
            *self = Self::Many(map);
        }
        target
    }

    // Dispatch sorts by formal ID before publishing these entries.
    pub(super) fn iter(&self) -> impl Iterator<Item = (&Id, &Id)> {
        let (pairs, map) = match self {
            Self::Few(pairs) => (pairs.as_slice(), None),
            Self::Many(map) => (&[][..], Some(map)),
        };
        pairs
            .iter()
            .map(|(k, v)| (k, v))
            .chain(map.into_iter().flatten())
    }

    pub(super) fn is_empty(&self) -> bool {
        matches!(self, Self::Few(pairs) if pairs.is_empty())
    }
}

impl<const N: usize> Index<&Id> for Names<N> {
    type Output = Id;

    fn index(&self, key: &Id) -> &Id {
        self.get(key).expect("bound scheme variable")
    }
}

#[cfg(test)]
mod tests;
