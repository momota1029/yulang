//! OptionInputs.Replay.all_depths. Uses of the same parameter can be
//! at different depths in a fixed sequence. The common argument of x
//! and just x can still be nil even when their payloads are disjoint.
use super::*;

#[cfg(test)]
mod report;

#[derive(Clone, Copy, Eq, PartialEq, Debug)]
enum Demand {
    One { end: Id, depth: usize },
    Mixed,
}

impl Graph {
    // Classify paths ending at a single layer of a declared option.
    // A different sink, or a second constraint on the path, prevents
    // using that path as evidence for removing a redundant edge.
    fn option_requirements(
        &self,
        after: Vec<Vec<Id>>,
        mut demands: Vec<Option<Demand>>,
    ) -> Vec<Option<Demand>> {
        let mut before = vec![vec![]; self.ports.len()];
        let mut todo = Vec::new();
        for (i, targets) in after.into_iter().enumerate() {
            if demands[i].is_none() && !self.free_option_argument(i) {
                demands[i] = Some(Demand::Mixed);
            }
            if demands[i].is_some() {
                todo.push(i);
            } else {
                for to in targets {
                    before[to].push(i);
                }
            }
        }
        while let Some(i) = todo.pop() {
            for &source in &before[i] {
                if demands[source] == demands[i] || demands[source] == Some(Demand::Mixed) {
                    continue;
                }
                demands[source] = if demands[source].is_none() {
                    demands[i]
                } else {
                    Some(Demand::Mixed)
                };
                todo.push(source);
            }
        }
        demands
    }

    fn free_option_argument(&self, id: Id) -> bool {
        let p = &self.ports[id];
        self.free_leaf(id) && !p.top && !p.annotated && p.lower == Bound::NEVER
    }

    // Only a known head disjoint from both constructors gives the
    // empty payload. An arbitrary leaf can itself be an option.
    fn excludes_option(&self, id: Id) -> bool {
        self.products.contains_key(&id)
            || self.lists.contains_key(&id)
            || self
                .variants
                .get(&id)
                .is_some_and(|(head, _)| !self.option_head(head) && head.owner != Nominal::Symbols)
            || self.leaf(id) && self.ports[id].upper.is_some_and(|b| !b.range)
    }

    pub(in super::super) fn may_meet_option_inputs(&self) -> bool {
        self.option_owner.is_some()
            && self.variants.len() >= 3
            && self.lists.len() >= 2
            && self.enum_sites.values().any(|&producer| producer)
            // LeafExtension.nested. No change to the pending edges can
            // create the two written layers that seed the backward pass.
            && self.lists.values().any(|&item| {
                self.ports[item].item_origin == ItemOrigin::Declaration
                    && self.enum_sites.get(&item) == Some(&false)
                    && self.option_payload(item).is_some_and(|child| {
                        self.enum_sites.get(&child) == Some(&false)
                            && self.option_payload(child).is_some()
                    })
            })
    }

    pub(in super::super) fn meet_option_inputs(&mut self) -> bool {
        if !self.may_meet_option_inputs() {
            return false;
        }
        // Reopening a written any can supply the annotated payload
        // through a fresh result port, before value propagation.
        let tops = self
            .pending
            .iter()
            .filter_map(|&(s, t)| self.ports[s].top.then_some(t))
            .collect::<PortSet>();
        // A declared product may reopen as a type variable between
        // separate supplied and required views. Only a directed
        // requirement constrains all inhabitants of that variable.
        let separated = self
            .pending
            .iter()
            .filter_map(|&(s, t)| {
                (self.products.contains_key(&t) && !self.provided.contains(&t)).then_some(s)
            })
            .collect::<PortSet>();
        let mut seeds = Vec::new();
        let mut heads = PortMap::default();
        let mut budget = TREE_LIMIT.saturating_add(self.ports.len() * 4);
        let mut path = Vec::new();
        for &item in self.lists.values() {
            if self.ports[item].item_origin != ItemOrigin::Declaration {
                continue;
            }
            let mut end = item;
            path.clear();
            while let Some(child) = self.option_payload(end) {
                if budget == 0 {
                    return false;
                }
                budget -= 1;
                if self.enum_sites.get(&end) != Some(&false) {
                    break;
                }
                path.push(end);
                end = child;
            }
            let top = self.leaf(end) && (self.ports[end].top || tops.contains(&end));
            if path.len() < 2 || !top && !self.excludes_option(end) && !separated.contains(&end) {
                continue;
            }
            if seeds.is_empty() {
                seeds.resize(self.ports.len(), None);
            }
            for (index, &id) in path.iter().rev().enumerate() {
                seeds[id] = Some(Demand::One {
                    end,
                    depth: index + 1,
                });
            }
            heads.insert(end, (self.variants[&item].0.clone(), top));
        }
        if seeds.is_empty() {
            return false;
        }
        let mut after = self.directed_demands(self.pending.iter().copied());
        self.propagate_structured_demands(&mut after, true);
        let labels = self.option_requirements(after, seeds);
        let mut bounds = std::collections::BTreeMap::new();
        for &(from, to) in &self.pending {
            if self.free_option_argument(from)
                && let Some(Demand::One { end, depth }) = labels[to]
            {
                let (lo, hi) = bounds.entry((from, end)).or_insert((depth, depth));
                *lo = depth.min(*lo);
                *hi = depth.max(*hi);
            }
        }
        bounds.retain(|_, (lo, hi)| *lo != *hi);
        if bounds.is_empty() {
            return false;
        }
        self.pending.retain(|&(from, to)| {
            let Some(Demand::One { end, depth }) = labels[to] else {
                return true;
            };
            let Some(&(_, hi)) = bounds.get(&(from, end)) else {
                return true;
            };
            // The never payload replaces the whole intersection. A
            // second edge to its original payload would force never
            // to share a physical layout with a record or sequence.
            heads[&end].1 && depth == hi
        });
        for ((from, end), depths) in bounds {
            #[cfg(test)]
            let start = self.pending.len();
            if !heads[&end].1 {
                let mut value = self.port();
                self.require(value, Bound::NEVER);
                for _ in 0..depths.0 {
                    value = self.variant(heads[&end].0.clone(), value, false);
                }
                self.flow(from, value);
            }
            #[cfg(test)]
            report::observe(self, &labels, from, end, depths, heads[&end].1, start);
        }
        true
    }
}
