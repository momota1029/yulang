//! The continuation can transfer a later occurrence, never the
//! request that produced it. Keep the signed row upper bound intact.
//! Restrict value flow only when the row has a single producer.
use super::*;

impl Graph {
    pub(in super::super) fn has_suffixes(&self) -> bool {
        self.families
            .as_ref()
            .is_some_and(|f| !f.suffixes.is_empty())
    }

    pub(in super::super) fn may_repeat(&self, row: Id) -> bool {
        if !self.row_roots.is_empty() {
            return self.repeated.contains(&row);
        }
        let mut seen = HashSet::new();
        let mut work = vec![row];
        while let Some(i) = work.pop() {
            if self.repeated.contains(&i) || !seen.insert(i) {
                return true;
            }
            work.extend_from_slice(&self.rows[i]);
        }
        let mut keys = HashSet::new();
        self.operations
            .iter()
            .any(|(at, op)| seen.contains(at) && !keys.insert((op.parent, op.op)))
    }

    // Row union is idempotent but the number of evaluations isn't.
    // Before collapsing SCCs, propagate at most two occurrences along
    // each edge. A cycle or two calls of one formal can feed a suffix
    // even if the reopened scheme has just one atom for that formal.
    pub(in super::super) fn mark_repeated(&mut self, tails: &[bool]) {
        if self.families.is_none() && !tails.contains(&true) {
            return;
        }
        let mut work: Vec<_> = tails
            .iter()
            .enumerate()
            .filter_map(|(i, &present)| present.then_some(i))
            .collect();
        work.extend(self.operations.iter().map(|&(i, _)| i));
        work.extend(self.repeated.iter().flat_map(|&i| [i, i]));
        if self.next.len() != tails.len() {
            self.next = vec![vec![]; tails.len()];
            for (i, before) in self.rows.iter().enumerate() {
                for &j in before {
                    self.next[j].push(i);
                }
            }
        }
        let mut count = vec![0u8; tails.len()];
        while let Some(i) = work.pop() {
            if count[i] == 2 {
                continue;
            }
            count[i] += 1;
            if count[i] == 2 {
                self.repeated.insert(i);
            }
            work.extend_from_slice(&self.next[i]);
        }
    }

    pub(in super::super::super) fn suffix(&mut self, action: Id, key: Key) -> Id {
        let raw = self.row();
        self.include(action, raw);
        self.families
            .get_or_insert_default()
            .suffixes
            .insert(raw, key);
        raw
    }

    // A repeated predecessor or a cycle can evaluate one site more
    // than once. A still-open computation can contain arbitrarily
    // many requests, even with only one use of its row variable.
    fn singleton(&self, row: Id, key: Key, formal: Option<Id>) -> bool {
        let mut seen = HashSet::new();
        let mut work = vec![row];
        let mut found = false;
        while let Some(i) = work.pop() {
            if !seen.insert(i) {
                return false;
            }
            if Some(i) == formal {
                if found {
                    return false;
                }
                found = true;
                continue;
            }
            if self.repeated.contains(&i)
                || self.grants.contains_key(&i)
                || self.exits.contains_key(&i)
            {
                return false;
            }
            work.extend_from_slice(&self.rows[i]);
        }
        for (at, op) in &self.operations {
            if (op.parent, op.op) == key && seen.contains(at) {
                if found || formal.is_some() {
                    return false;
                }
                found = true;
            }
        }
        found
    }

    pub(super) fn empty_suffixes(&self, suffixes: &HashMap<Id, Key>) -> HashSet<(Id, Key)> {
        suffixes
            .iter()
            .filter_map(|(&row, &key)| self.singleton(row, key, None).then_some((row, key)))
            .collect()
    }

    pub(in super::super) fn project_suffixes(&self, to: Id, atoms: &[Atom]) -> Box<[(Id, Key)]> {
        let Some(f) = &self.families else {
            return Box::default();
        };
        if f.suffixes.is_empty() {
            return Box::default();
        }
        let mut paths = Vec::new();
        for atom in atoms {
            let Atom::Return(from, Transport::Call, removed, None) = atom else {
                continue;
            };
            let Some(grant) = self.contract(*from) else {
                continue;
            };
            for &key in f.suffixes.values() {
                if !grant.permission.allows(key.0) || removed.contains(&key) {
                    continue;
                }
                let bypass = self.filtered(
                    *from,
                    key,
                    &mut HashSet::new(),
                    |i| f.suffixes.get(&i) == Some(&key) && self.singleton(i, key, Some(*from)),
                    |i| i == to,
                );
                if !bypass {
                    paths.push((*from, key));
                }
            }
        }
        paths.sort_unstable();
        paths.dedup();
        paths.into()
    }
}
