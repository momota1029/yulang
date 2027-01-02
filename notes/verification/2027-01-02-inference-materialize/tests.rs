#[cfg(test)]
mod tests {
    use super::super::{Buffers, Graph};
    use super::*;

    #[test]
    fn siblings_and_probes_keep_separate_upper_bounds() {
        let mut buffers = Buffers::default();
        buffers.use_for(Graph::default(), |g| {
            let x = g.port();
            let b = Bound::scalar(Base::Int);
            let left = g.column_literal(b);
            let right = g.column_literal(b);
            let alias = left;
            assert_eq!((x, left, right), (0, 1, 2));
            assert_eq!(g.ports.dense.len(), 1);
            assert_eq!(
                g.positive_ports().map(|(i, _)| i).collect::<Vec<_>>(),
                [1, 2]
            );
            assert_eq!(g.ports.dense.len(), 1);
            let mut fork = g.snapshot();
            fork.require(alias, Bound::scalar(Base::Str));
            assert_eq!(fork.ports.dense.len(), 2);
            assert_eq!(fork.ports[left].upper, Some(Bound::scalar(Base::Str)));
            assert_eq!(fork.ports[right].upper, None);
            assert_eq!(g.ports[left].upper, None);
            g.require(right, b);
            assert_eq!(g.ports[left].upper, None);
            assert_eq!(g.ports[right].upper, Some(b));
            assert_eq!(fork.ports[right].upper, None);
            assert_eq!(g.port(), 3);
            let mut child = fork.snapshot();
            assert_eq!(child.port(), 3);
            child.ports.iter_mut().for_each(|p| p.upper = None);
            assert_eq!(child.ports.len(), 4);
            assert_eq!(child.ports.dense.len(), 4);
            assert_eq!(child.ports[right].lower, b);
            assert!(fork.ports[left].upper.is_some());
        });
        buffers.use_for(Graph::default(), |g| {
            assert_eq!(g.port(), 0);
            assert_eq!(g.ports[0].lower, Bound::NEVER);
            assert_eq!(g.ports[0].upper, None);
        });
    }

    #[test]
    fn repeated_writes_truncate_and_reopen_match_a_dense_array() {
        let mut slots = Values::default();
        let mut model = Vec::<Port>::new();
        let atoms = [Base::Int, Base::Bool, Base::Str, Base::Rat, Base::Float];
        for round in 0..40 {
            for (i, b) in atoms.into_iter().enumerate() {
                let lower = Bound::scalar(b);
                slots.literal(lower, i != round % 5);
                model.push(Port {
                    lower,
                    ..Port::default()
                });
            }
            for i in [round, 2 * round, round] {
                let cap = Some(Bound::scalar(atoms[(round + i) % 5]));
                slots[i].upper = cap;
                model[i].upper = cap;
            }
            if round % 3 == 2 {
                slots.truncate(model.len() - 2);
                model.truncate(model.len() - 2);
            }
            assert_eq!(slots.len(), model.len());
            for (actual, expected) in slots.iter().zip(&model) {
                assert_eq!(
                    (actual.lower, actual.upper),
                    (expected.lower, expected.upper)
                );
            }
        }
    }
}

// The existing buffer-reuse tests inspect the backing allocation.
#[cfg(test)]
impl Values {
    pub(super) fn reserve(&mut self, additional: usize) {
        self.dense.reserve(additional);
    }
    pub(super) fn capacity(&self) -> usize {
        self.dense.capacity()
    }
}
