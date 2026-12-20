//! StoredReplay.Projection.diagonal_iff. A stored value can first flow
//! through calls, with only part of it observed later. Wait until every
//! product and arrow has been decomposed. A component not observed by the
//! client, nor constrained by any other request or bound, can use the
//! corresponding visible slot as its existential witness.
//!
//! One graph walk for all deferred openings. A change is still only a
//! substitution at a dictionary occurrence. Never rewrite value flow.
use super::*;
use std::ops::Range;

#[cfg(test)]
mod replay;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Decision {
    Blocked,
    None,
    Only(usize),
    Many,
}

struct Components {
    row: usize,
    class: Vec<Id>,
    observed: Vec<bool>,
    #[cfg(test)]
    forest: Vec<(Id, Id)>,
}

impl Graph {
    pub(in super::super::super::super) fn defer_projection(
        &mut self,
        range: Range<usize>,
        root: Id,
    ) {
        if self.members.len() == 1 && self.initializer.is_none() {
            self.role_slots
                .get_or_insert_default()
                .deferred
                .push((range, root));
        }
    }

    pub(in super::super::super) fn settle_projections(&mut self) {
        let Some(slots) = self.role_slots.as_mut() else {
            return;
        };
        let deferred = std::mem::take(&mut slots.deferred);
        if deferred.is_empty() {
            return;
        }
        // Classify once, before choosing any witnesses. Multiple families
        // are disjoint by their original slot ranges.
        let c = self.components();
        #[cfg(test)]
        let mut before = None;
        #[cfg(test)]
        stored::replay::audit(|_| before = Some((self.clone(), Vec::new())));
        for (range, root) in deferred {
            let decision = self.decide_projection(&range, root, c.as_ref());
            #[cfg(test)]
            if let Some((_, choices)) = &mut before {
                choices.push((range.clone(), root, decision));
            }
            let Decision::Only(focus) = decision else {
                continue;
            };
            let (receiver, k, _) = &self.elements[focus];
            let receiver = *receiver;
            let origin = k.as_ref().unwrap().member.as_ref().unwrap().clone();
            for i in range {
                if i == focus {
                    continue;
                }
                let (source, key, item) = &mut self.elements[i];
                let key = key.as_mut().unwrap();
                *source = receiver;
                key.port = receiver;
                if Some(&origin) != key.member.as_ref() {
                    self.role_slots
                        .as_mut()
                        .unwrap()
                        .projected
                        .get_or_insert_default()
                        .insert(*item, origin.clone());
                }
            }
        }
        #[cfg(test)]
        if let Some((old, choices)) = before {
            stored::replay::audit(|out| replay::record(&old, self, c.as_ref(), &choices, out));
        }
    }

    fn decide_projection(
        &self,
        range: &Range<usize>,
        root: Id,
        c: Option<&Components>,
    ) -> Decision {
        let Some(c) = c else {
            return Decision::Blocked;
        };
        // A shape pass can solve indexing requests and renumber the
        // remaining slots. Never reuse an index after such a shift.
        let Some(ds) = self.elements.get(range.clone()) else {
            return Decision::Blocked;
        };
        let slots = &self.role_slots.as_ref().unwrap().outgoing;
        if ds.iter().enumerate().any(|(i, (source, k, item))| {
            let member = k.as_ref().unwrap().member.as_ref().unwrap();
            k.as_ref().unwrap().port != *source
                || slots.get(&(*item, member.range.start)) != Some(&(root, i))
        }) {
            return Decision::Blocked;
        }
        let mut used = range.clone().filter(|&i| c.used(&self.elements[i]));
        match (used.next(), used.next()) {
            (None, _) => Decision::None,
            (Some(i), None) => Decision::Only(i),
            _ => Decision::Many,
        }
    }

    fn components(&self) -> Option<Components> {
        // Only ordinary scalar and row inclusions are diagonal. A
        // boundary with its own transformation needs a separate proof.
        if self.probing
            || self.members.len() != 1
            || self.initializer.is_some()
            || !self.shared.is_empty()
            || !self.weak_names.is_empty()
            || !self.variants.is_empty()
            || !self.lists.is_empty()
            || !self.defaults.is_empty()
            || self.template.is_some()
            || !self.product_bounds.is_empty()
            || !self.pure_rows.is_empty()
            || !self.displays.is_empty()
            || !self.rigid.is_empty()
            || !self.computations.is_empty()
            || !self.grants.is_empty()
            || self.families.is_some()
            || !self.conversions.is_empty()
            || !self.handled.is_empty()
            || !self.local_rows.is_empty()
            || !self.operations.is_empty()
            || self.has_suffixes()
            || self.has_assumptions()
            || !self.value_roots.is_empty()
            || self.elements.iter().any(|(_, k, _)| {
                !k.as_ref().is_some_and(|k| {
                    k.unary().is_some()
                        && k.member.is_some()
                        && !k.explicit
                        && !k.collection
                        && k.consumed.is_empty()
                })
            })
        {
            return None;
        }
        let offset = self.ports.len();
        let mut adj = vec![Vec::new(); offset + self.rows.len()];
        let mut link = |i: Id, j: Id| {
            adj[i].push(j);
            adj[j].push(i);
        };
        for (i, p) in self.ports.iter().enumerate() {
            for &j in &p.before {
                link(i, j);
            }
        }
        for (i, row) in self.rows.iter().enumerate() {
            for &j in row {
                link(offset + i, offset + j);
            }
        }
        #[cfg(test)]
        let mut forest = Vec::new();
        let mut class = vec![usize::MAX; adj.len()];
        let mut todo = Vec::new();
        for i in 0..class.len() {
            if class[i] != usize::MAX {
                continue;
            }
            todo.push(i);
            class[i] = i;
            while let Some(j) = todo.pop() {
                for &k in &adj[j] {
                    if class[k] == usize::MAX {
                        #[cfg(test)]
                        forest.push((k, j));
                        class[k] = i;
                        todo.push(k);
                    }
                }
            }
        }
        let mut observed = vec![false; adj.len()];
        let mut block = |i: Id| observed[class[i]] = true;
        self.mark_interface(
            self.members.iter().chain(&self.projections).copied(),
            |i, _| {
                block(i);
                if let Some(a) = self.ports[i].arrow {
                    block(offset + a.latent);
                }
            },
        );
        for (i, p) in self.ports.iter().enumerate() {
            if p.lower != Bound::NEVER
                || p.upper.is_some()
                || p.annotated
                || p.dividing
                || !self.leaf(i)
            {
                block(i);
            }
        }
        for (&call, &(receiver, _)) in &self.calls {
            block(offset + call);
            block(offset + receiver);
        }
        for &(a, b, _) in &self.origins.calls_at {
            block(a);
            block(b);
        }
        for &(a, b, _) in &self.operators {
            block(a);
            block(b);
        }
        for &(a, b, _) in &self.comparisons {
            block(a);
            block(b);
        }
        for &(a, _) in &self.origins.direct_demands {
            block(a);
        }
        // A block touching two request ports cannot move to two
        // different witnesses. Leave both original requests untouched.
        let mut marked = vec![false; class.len()];
        let mut mark = |p: Id| {
            if std::mem::replace(&mut marked[class[p]], true) {
                block(p);
            }
        };
        for (source, k, item) in &self.elements {
            mark(*source);
            if k.as_ref()?.port != *source {
                mark(k.as_ref()?.port);
            }
            mark(*item);
            for &(_, r) in &k.as_ref()?.rows {
                mark(offset + r);
            }
        }
        #[cfg(test)]
        forest.reverse();
        Some(Components {
            row: offset,
            class,
            observed,
            #[cfg(test)]
            forest,
        })
    }
}

impl Components {
    fn used(&self, (receiver, k, item): &(Id, Option<Selector>, Id)) -> bool {
        let blocked = |x: Id| self.observed[self.class[x]];
        blocked(*receiver)
            || blocked(*item)
            || k.as_ref()
                .unwrap()
                .rows
                .iter()
                .any(|(_, r)| blocked(self.row + r))
    }
}
