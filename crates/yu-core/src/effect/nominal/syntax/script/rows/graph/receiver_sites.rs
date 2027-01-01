//! A projection for one batch of receiver decisions (ReceiverSites).
//! A site flows *against* value flow. Once the original suppliers have
//! contributed, only a future output port can still wake that site.
use super::*;
use smallvec::SmallVec;

type Readers = SmallVec<[usize; 1]>;

#[derive(Default)]
pub(in super::super) struct ReceiverSites {
    // Indexed by the terminal output of a still pending application.
    waiting: PortMap<Readers>,
    // Kept per occurrence, even for two reads of the same receiver.
    facts: SmallVec<[Fact; 4]>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in super::super) enum Receiver {
    Library(&'static str),
    Declared(Arc<str>),
}

#[derive(Default)]
struct Fact {
    lower: Bound,
    shape: Option<Receiver>,
}

impl Fact {
    fn owner(&self) -> Option<Receiver> {
        if let Some(owner) = &self.shape {
            return (self.lower == Bound::NEVER).then(|| owner.clone());
        }
        if self.lower == Bound::scalar(Base::Str) {
            Some(Receiver::Library(text::STRINGS))
        } else if self.lower == Bound::scalar(Base::Float) {
            Some(Receiver::Library(text::FLOATS))
        } else {
            None
        }
    }

    fn add(&mut self, owner: &Receiver) -> Option<()> {
        match owner {
            Receiver::Library(text::STRINGS) => {
                self.lower = self.lower.join(Bound::scalar(Base::Str))
            }
            Receiver::Library(text::FLOATS) => {
                self.lower = self.lower.join(Bound::scalar(Base::Float))
            }
            other if self.shape.as_ref().is_none_or(|old| old == other) => {
                self.shape = Some(other.clone())
            }
            _ => return None,
        }
        Some(())
    }
}

impl ReceiverSites {
    // Old edges are read only here. Application results are the exposed
    // ports. Project out all intermediate aliases and discard the index.
    pub(in super::super) fn project(
        g: &Graph,
        sites: impl ExactSizeIterator<Item = (Id, Id)> + Clone,
    ) -> Option<Self> {
        if !g.stable_field_inputs() || !g.defaults.is_empty() || g.has_dense_operations() {
            return None;
        }
        let mut view = Self::default();
        let mut budget = g.ports.len() + g.pending.len() + sites.len();
        if sites.len() > 1 {
            for (_, mut out) in sites.clone() {
                while let Some(next) = g.arrow_output(out) {
                    budget = budget.checked_sub(1)?;
                    out = next;
                }
                if view.waiting.insert(out, Readers::new()).is_some() {
                    return None;
                }
            }
        }
        // Values that acquire a constructed head are checked again on
        // the finished graph. A required upper alone never selects a method.
        let mut inputs = inputs::Inputs::default();
        for &(a, b) in &g.pending {
            inputs.push(b, a);
        }
        let mut stack = SmallVec::<[Id; 8]>::new();
        let mut seen = PortMap::default();
        for (s, (root, _)) in sites.enumerate() {
            let mut fact = Fact::default();
            stack.push(root);
            while let Some(b) = stack.pop() {
                // Do not materialize the product of sites and suppliers
                // on heavily shared graphs. The ordinary solve remains available.
                budget = budget.checked_sub(1)?;
                if seen.insert(b, s) == Some(s) {
                    continue;
                }
                if g.has_list(b) {
                    if g.list_sites.get(&b) == Some(&true) {
                        fact.add(&Receiver::Library(text::LIST))?;
                    }
                } else if let Some(head) = g.declared_head(b) {
                    if head.layout.is_none() || g.is_reference(b) {
                        return None;
                    }
                    if g.enum_sites.get(&b) == Some(&true) {
                        fact.add(&Receiver::Declared(head.name.clone()))?;
                    }
                } else if !g.leaf(b) {
                    return None;
                }
                fact.lower = fact.lower.join(g.ports[b].lower);
                if let Some(readers) = view.waiting.get_mut(&b) {
                    readers.push(s);
                }
                stack.extend_from_slice(&g.before[b]);
                stack.extend_from_slice(&inputs[b]);
            }
            view.facts.push(fact);
        }
        Some(view)
    }

    pub(in super::super) fn owner(&self, site: usize) -> Option<Receiver> {
        self.facts[site].owner()
    }

    // A fixed output of an opened scheme adds a supplier to its exposed
    // result. The selector need not materialize the interior of that scheme.
    pub(in super::super) fn supply(
        &mut self,
        output: Id,
        owner: Receiver,
        mut wake: impl FnMut(usize),
    ) -> Option<()> {
        let Some(readers) = self.waiting.remove(&output) else {
            return Some(());
        };
        for s in readers {
            let fact = &mut self.facts[s];
            let before = fact.owner();
            fact.add(&owner)?;
            if fact.owner()? != owner {
                return None;
            }
            if before.is_none() {
                wake(s);
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_shared_prefix_cannot_spend_a_product_of_ports_and_reads() {
        let mut g = Graph::default();
        let mut prev = g.literal(Bound::scalar(Base::Str));
        for _ in 0..32 {
            let x = g.port();
            g.flow(prev, x);
            prev = x;
        }
        let sites: Vec<_> = (0..32).map(|_| (prev, g.port())).collect();
        assert!(ReceiverSites::project(&g, sites.into_iter()).is_none());
        assert_eq!(g.solve(), Some(true));
        assert_eq!(g.receiver_bound(prev), Bound::scalar(Base::Str));
    }

    #[test]
    fn incompatible_outputs_discard_the_plan() {
        let mut g = Graph::default();
        let a = g.port();
        let b = g.port();
        let v = g.port();
        let result = g.port();
        g.flow(a, v);
        g.flow(b, v);
        let sites = [(v, result), (result, a), (result, b)];
        let mut view = ReceiverSites::project(&g, sites.into_iter()).unwrap();
        let mut wake = Vec::new();
        view.supply(a, Receiver::Library(text::STRINGS), |s| wake.push(s))
            .unwrap();
        assert!(
            view.supply(b, Receiver::Library(text::FLOATS), |s| wake.push(s))
                .is_none()
        );
        assert_eq!(wake, [0]);
    }

    #[test]
    fn two_reads_wake_once_through_an_alias_cycle() {
        let mut g = Graph::default();
        let a = g.port();
        let b = g.port();
        let c = g.port();
        let other = g.port();
        let first = g.port();
        let second = g.port();
        let out = g.port();
        g.flow(a, b);
        g.flow(b, c);
        g.flow(c, b);
        g.flow(a, c);
        let sites = [(other, a), (c, first), (c, second), (other, out)];
        let mut view = ReceiverSites::project(&g, sites.into_iter()).unwrap();
        assert_eq!(view.waiting[&a].as_slice(), [1, 2]);
        let mut awake = Vec::new();
        view.supply(a, Receiver::Library(text::STRINGS), |s| awake.push(s))
            .unwrap();
        assert_eq!(awake, [1, 2]);
        assert_eq!(view.owner(3), None);
        g.supply(a, Bound::scalar(Base::Str));
        assert_eq!(g.solve(), Some(true));
        assert_eq!(g.receiver_bound(c), view.facts[1].lower);
    }

    #[test]
    fn a_requirement_cannot_supply_a_method_or_complete_a_cycle() {
        let mut g = Graph::default();
        let a = g.port();
        let b = g.port();
        g.require(a, Bound::scalar(Base::Str));
        g.flow(a, b);
        g.flow(b, a);
        let view = ReceiverSites::project(&g, [(a, b), (b, a)].into_iter()).unwrap();
        assert_eq!(view.owner(0), None);
        assert_eq!(view.owner(1), None);
    }

    #[test]
    fn a_late_output_joins_existing_evidence_at_the_site() {
        let mut g = Graph::default();
        let x = g.literal(Bound::scalar(Base::Int));
        let a = g.port();
        let y = g.port();
        let z = g.port();
        g.flow(x, y);
        g.flow(a, y);
        let mut view = ReceiverSites::project(&g, [(y, z), (x, a)].into_iter()).unwrap();
        assert_eq!(view.owner(0), None);
        let mut ready = Vec::new();
        view.supply(a, Receiver::Library(text::FLOATS), |s| ready.push(s))
            .unwrap();
        assert_eq!(ready, [0]);
        assert_eq!(view.owner(0), Some(Receiver::Library(text::FLOATS)));
        assert_eq!(view.owner(1), None);
        g.supply(a, Bound::scalar(Base::Float));
        assert_eq!(g.solve(), Some(true));
        assert_eq!(g.receiver_bound(y), view.facts[0].lower);
    }
}
