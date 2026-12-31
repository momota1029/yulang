//! JoinOrder.groups_map and scan_exact. Two visits can compete for
//! the last units of a shared budget. Hash every insertion with the
//! original number, including inserts that replace an earlier plan.
use super::{Graph, Id};
use std::hash::{Hash, Hasher};

pub(in super::super) type JoinMap<V> = rustc_hash::FxHashMap<Key, V>;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in super::super) struct Key {
    pub(in super::super) port: Id,
    logical: Id,
}

impl Graph {
    pub(in super::super) fn join_key(&self, port: Id) -> Key {
        let logical = if self.has_direct() {
            self.logical_id(port)
        } else {
            port
        };
        Key { port, logical }
    }
}

impl Hash for Key {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.logical.hash(h);
    }
}

#[cfg(test)]
mod tests {
    use super::super::{PortMap, ProductLinks};
    use super::*;

    #[test]
    fn same_visits_after_gaps_collisions_and_replacements() {
        for n in 1..=96 {
            let mut compact = JoinMap::<ProductLinks>::default();
            let mut full = PortMap::<ProductLinks>::default();
            let old = |p: Id| p + p / 3 + 5 * usize::from(p >= n / 2);
            for i in 0..3 * n {
                let port = (i * 13 + i / n) % n;
                let logical = old(port);
                full.entry(logical).or_default().push(i);
                compact.entry(Key { port, logical }).or_default().push(i);
            }
            let scan = compact.iter().map(|(key, xs)| (old(key.port), xs));
            assert!(scan.clone().eq(full.iter().map(|(&i, xs)| (i, xs))));
            let mut last = PortMap::default();
            for (i, _) in scan {
                last.insert(i % 3, i);
            }
            let expected: PortMap<_> = full.keys().map(|&i| (i % 3, i)).collect();
            assert_eq!(last, expected);
        }
    }
}
