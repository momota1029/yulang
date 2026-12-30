//! A local hand-off between two upper passes on the same ports.
//! See Upper.Delta.resume. The first pass returns its empty stack only
//! for canonical caps. Copying a raw Int | Rat into an empty slot and
//! meeting it there again can change the representation on a second pass.
use super::*;

#[derive(Default)]
pub(super) struct UpperDelta(pub(super) Option<Vec<Id>>);

impl UpperDelta {
    // Between passes, callers only tighten caps with canonical demands
    // or add edges. Record the *sender* of each such change. A port
    // without a cap will be scheduled if it acquires one on propagation.
    pub(super) fn changed(&mut self, g: &Graph, i: Id) {
        if let Some(work) = &mut self.0
            && g.ports[i].upper.is_some()
            && !g.ports[i].before.is_empty()
        {
            work.push(i);
        }
    }

    pub(super) fn finish(mut self, g: &mut Graph) {
        if self.0.is_none() {
            g.propagate_upper_bounds();
        } else {
            self.close(g);
        }
    }

    pub(super) fn close(&mut self, g: &mut Graph) {
        let Some(work) = self.0.take() else {
            *self = g.start_upper::<true>();
            return;
        };
        #[cfg(test)]
        let before = g.ports.iter().map(|p| p.upper).collect();
        self.0 = Some(g.send_upper(
            work,
            #[cfg(test)]
            None,
        ));
        #[cfg(test)]
        upper_probe::compare_resumed(g, before);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn added_edges_and_tightenings_match_a_fresh_pass_on_every_three_port_graph() {
        for mask in 0..512 {
            let mut g = Graph::default();
            for i in 0..3 {
                let id = g.port();
                g.ports[id]
                    .before
                    .extend((0..3).filter(|j| mask & (1 << (3 * i + j)) != 0));
            }
            g.require(0, Bound::scalar(Base::Float));
            g.require(1, Bound::scalar(Base::Rat));
            let mut upper = g.start_upper::<true>();
            assert!(upper.0.is_some());
            // Even an unchanged cap must cross a new edge.
            g.ports[1].before.push(2);
            upper.changed(&g, 1);
            upper.close(&mut g);
            assert_eq!(g.ports[2].upper, Some(Bound::scalar(Base::Rat)));
            g.require(2, Bound::scalar(Base::Str));
            upper.changed(&g, 2);
            upper.changed(&g, 2);
            upper.close(&mut g);
            assert_eq!(g.ports[2].upper, Some(Bound::NEVER));
            upper.finish(&mut g);
        }
    }

    #[test]
    fn repeated_passes_preserve_normalization_of_copied_raw_tags() {
        let mut g = Graph::default();
        let source = g.port();
        let target = g.port();
        g.ports[target].before.push(source);
        let mut raw = Bound::scalar(Base::Rat);
        raw.scalars = raw.scalars.join(Union::atom(Base::Int));
        g.require(target, raw);
        let upper = g.start_upper::<true>();
        assert_eq!(g.ports[source].upper, Some(raw));
        upper.finish(&mut g);
        assert_eq!(g.ports[source].upper, Some(Bound::scalar(Base::Rat)));
    }
}
