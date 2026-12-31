//! Read one immutable solution for all the receiver decisions in a wave.
//! The live graph getting the selected edges is deliberately not borrowed.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in super::super) enum Collection {
    Range,
    List,
    // Neither a constructor nor a scalar companion is available
    // before installing the receiver's own requirements.
    Open,
}

pub(in super::super) struct ReceiverFacts<'g> {
    graph: &'g Graph,
    cones: Cones<Bound>,
}

impl Graph {
    pub(in super::super) fn collection(&self, i: Id) -> Option<Collection> {
        let p = &self.ports[i];
        if self.has_top
            || p.arrow.is_some()
            || self.has_casts()
            || self.variants.contains_key(&i)
            || self.products.contains_key(&i)
        {
            return None;
        }
        // Shape requirements are never a positive range witness.
        if self.lists.contains_key(&i) {
            return (p.lower == Bound::NEVER).then_some(Collection::List);
        }
        (p.lower == Bound::RANGE).then_some(Collection::Range)
    }

    pub(in super::super) fn receiver_facts(&self) -> ReceiverFacts<'_> {
        ReceiverFacts {
            graph: self,
            cones: Cones::default(),
        }
    }
}

impl<'g> ReceiverFacts<'g> {
    pub(in super::super) fn empty_receiver(&mut self, i: Id) -> bool {
        self.graph.free_leaf(i) && !self.graph.is_top(i) && self.bound(i) == Bound::NEVER
    }

    pub(in super::super) fn graph(&self) -> &'g Graph {
        self.graph
    }

    // ReceiverCone.mixed_cover. Normalize even a singleton contribution.
    pub(in super::super) fn bound(&mut self, i: Id) -> Bound {
        let ports = &self.graph.ports;
        // A local value or a direct use of one supplier needs no
        // table. This lookahead is bounded independently of fan-in.
        match &self.graph.before[i] {
            [] => return ports[i].lower.join(Bound::NEVER),
            &[j] if self.graph.before[j].is_empty() => return ports[i].lower.join(ports[j].lower),
            _ => (),
        }
        self.cones.read(
            i,
            |v| &self.graph.before[v],
            |v| ports[v].lower.join(Bound::NEVER),
            |a, b| *a = a.join(b),
        )
    }

    pub(in super::super) fn record_kind(&mut self, i: Id) -> Option<bool> {
        // ReceiverCone.record_kind_bool includes noncanonical raw inputs.
        self.graph
            .record_kind_with(i, || self.bound(i) != Bound::NEVER)
    }

    pub(in super::super) fn companion<'a>(
        &mut self,
        i: Id,
        all: &text::Lookup<'a>,
    ) -> Option<&'a text::Interface> {
        self.graph.companion_with(i, all, || self.bound(i))
    }

    pub(in super::super) fn effect_receiver(&mut self, i: Id) -> bool {
        // §5.8a. A known string has already had companion priority.
        let lower = self.bound(i);
        self.graph.ports[i].arrow.is_none()
            && (lower == Bound::scalar(Base::Str) || !lower.scalars.contains(Base::Str))
    }

    pub(in super::super) fn unknown_tuple(&mut self, i: Id) -> bool {
        let p = &self.graph.ports[i];
        !p.annotated() && !p.top() && self.graph.free_leaf(i) && self.bound(i) == Bound::NEVER
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_observations_of_shared_prefixes_charge_each_edge_once() {
        for n in [32, 128, 512] {
            let mut g = Graph::default();
            let start = g.literal(Bound {
                scalars: Union::atom(Base::Int).join(Union::atom(Base::Rat)),
                ..Bound::NEVER
            });
            let mut last = start;
            for _ in 0..n {
                let next = g.port();
                g.before.push(next, last);
                last = next;
            }
            let mut facts = g.receiver_facts();
            for i in 0..=n {
                assert_eq!(facts.record_kind(i), Some(false));
                assert_eq!(facts.bound(i), Bound::scalar(Base::Rat));
                assert!(!facts.unknown_tuple(i));
                assert!(facts.effect_receiver(i));
            }
            assert_eq!(facts.cones.edges, n);
        }
    }

    #[test]
    fn compare_every_three_port_relation_in_both_query_orders() {
        for mask in 0..512 {
            let mut g = Graph::default();
            let a = g.literal(Bound::scalar(Base::Str));
            let b = g.port();
            let c = g.literal(Bound::RANGE);
            for i in 0..3 {
                for j in 0..3 {
                    if mask & (1 << (3 * i + j)) != 0 {
                        g.before.push(i, j);
                    }
                }
            }
            for roots in [[a, b, c], [c, b, a]] {
                let mut facts = g.receiver_facts();
                for i in roots {
                    assert_eq!(facts.bound(i), g.receiver_bound(i));
                    assert_eq!(facts.record_kind(i), g.record_kind(i));
                    assert_eq!(facts.unknown_tuple(i), g.unconstrained(i));
                }
                assert!(
                    facts.cones.edges
                        <= (0..g.ports.len()).map(|i| g.before[i].len()).sum::<usize>()
                );
            }
        }
    }
}
