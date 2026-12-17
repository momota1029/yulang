//! DispatchMap.{get_iff,faithful,work}. Attach a representation to a
//! scalar occurrence after solving. The selected branch supplies the data,
//! while the common type supplies the key used by later dictionaries.
use super::*;

#[cfg(test)]
mod observations;

struct Table {
    wide: Vec<bool>,
    rational: Vec<bool>,
}

impl Table {
    fn build(g: &Graph) -> Option<Self> {
        // Most components have no nontrivial numeric widening.
        if !g
            .ports
            .iter()
            .any(|p| p.lower.scalars.contains(Base::Rat) || p.lower.scalars.contains(Base::Float))
        {
            #[cfg(test)]
            observations::record(g, None);
            return None;
        }
        let mut after = vec![Vec::new(); g.ports.len()];
        for (to, port) in g.ports.iter().enumerate() {
            for &from in &port.before {
                after[from].push(to);
            }
        }
        let mut work = Vec::new();
        let mut collect = |base: Base| {
            let mut hit = vec![false; after.len()];
            for (i, port) in g.ports.iter().enumerate() {
                let least = g
                    .assumed
                    .alternatives
                    .get(i)
                    .copied()
                    .flatten()
                    .unwrap_or(port.lower);
                if least.scalars.downward().contains(base) {
                    work.push(i);
                }
            }
            if work.is_empty() {
                return hit;
            }
            mark(&after, &mut hit, &mut work);
            let ceiling = Bound::scalar(base);
            for (i, port) in g.ports.iter().enumerate() {
                if port.lower.join(ceiling) != ceiling {
                    work.push(i);
                }
            }
            if !work.is_empty() {
                let mut excluded = vec![false; after.len()];
                mark(&after, &mut excluded, &mut work);
                for (x, over) in hit.iter_mut().zip(excluded) {
                    *x &= !over;
                }
            }
            hit
        };
        let table = Self {
            wide: collect(Base::Float),
            rational: collect(Base::Rat),
        };
        #[cfg(test)]
        observations::record(g, Some(&table));
        Some(table)
    }

    fn get(&self, i: Id) -> Option<Base> {
        if self.wide[i] {
            Some(Base::Float)
        } else if self.rational[i] {
            Some(Base::Rat)
        } else {
            None
        }
    }
}

// SccProjection.Broadcast.fromTranspose, with the seed list already on
// the stack. A port contributes its outgoing edges once per predicate.
fn mark(after: &[Vec<Id>], bits: &mut [bool], work: &mut Vec<Id>) {
    while let Some(i) = work.pop() {
        if !std::mem::replace(&mut bits[i], true) {
            work.extend_from_slice(&after[i]);
        }
    }
}

impl Graph {
    pub(in super::super) fn representation_site(&mut self, i: Id, n: &Node) {
        self.representation_sites.push((i, n.clone()));
    }

    pub(in super::super) fn take_representations(&mut self) -> Vec<(Node, Base)> {
        let mut plans = std::mem::take(&mut self.inner_representations);
        let sites = std::mem::take(&mut self.representation_sites);
        if !sites.is_empty()
            && let Some(table) = Table::build(self)
        {
            plans.extend(
                sites
                    .into_iter()
                    .filter_map(|(i, n)| Some((n, table.get(i)?))),
            );
        }
        plans
    }
}

impl Driver<'_> {
    // A tag is an upper bound. Conversion stays lazy (Data::represented)
    // so a display of the unconverted payload keeps the original value.
    pub(in super::super::super) fn at_representation(&self, node: &Node, value: Data) -> Data {
        if self.representations.is_empty() {
            return value;
        }
        let Some(actual) = value.upper_tag() else {
            return value;
        };
        if let Some(&b) = self.representations.get(node)
            && b != actual
            && actual.below(b)
            && let Data::Scalar(_, e) | Data::Inferred(e, _) = value
        {
            Data::Inferred(e, Some(b))
        } else {
            value
        }
    }
}
