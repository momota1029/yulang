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
            && !g.before[i].is_empty()
        {
            work.push(i);
        }
    }

    pub(super) fn finish(mut self, g: &mut Graph) {
        if self.0.is_none() {
            g.path_bounds::<false>();
        } else {
            self.close(g);
        }
    }

    fn seeds(&mut self) -> Option<Vec<Id>> {
        let mut work = self.0.take()?;
        // A shared carrier can acquire one new edge per demand. Sending
        // once per edge would rescan the entire growing adjacency each
        // time. Use the same order as the full stack, without a bitmap
        // over unrelated ports. Subsequent strict changes still requeue.
        work.sort_unstable();
        work.dedup();
        Some(work)
    }

    pub(super) fn close(&mut self, g: &mut Graph) {
        if self.0.is_none() {
            *self = g.path_bounds::<true>();
        } else {
            self.resume(g, |_| {});
        }
    }

    // Observe only actual changes on edges. Callers that watch the
    // result also observe their own direct demands between passes.
    pub(super) fn resume(&mut self, g: &mut Graph, changed: impl FnMut(Id)) {
        let work = self.seeds().expect("resuming a canonical upper pass");
        #[cfg(test)]
        let before = g.ports.iter().map(|p| p.upper).collect();
        self.0 = Some(g.send_upper(
            work,
            changed,
            #[cfg(test)]
            None,
        ));
        #[cfg(test)]
        {
            // A cold replay could itself register a missing cap.
            g.assert_support();
            upper_probe::compare_resumed(g, before);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn operator_selection_resends_only_for_a_tightening_or_a_new_supplier() {
        let numeric = Bound::scalar(Base::Float);
        for (op, prior, after, resend) in [
            (Arithmetic::Add, numeric, numeric, false),
            (
                Arithmetic::Add,
                Bound::scalar(Base::Int),
                Bound::scalar(Base::Int),
                false,
            ),
            (
                Arithmetic::Add,
                Bound::scalar(Base::Bool),
                Bound::NEVER,
                true,
            ),
            (Arithmetic::Div, numeric, numeric, true),
        ] {
            let mut g = Graph::default();
            // An unrelated formal triggers the initial closure before selection.
            let input = g.port();
            let result = g.port();
            let row = g.row();
            let member = g.arrow(input, result, row);
            g.members.push(member);
            let carrier = g.literal(Bound::scalar(Base::Int));
            let out = g.port();
            let supplier = g.port();
            g.before.push(out, supplier);
            g.require(out, prior);
            g.request(carrier, out, op);
            let mut delta = UpperDelta::default();
            assert_eq!(g.resolve_operators(&mut delta), Some(true));
            assert_eq!(g.ports[supplier].upper, Some(prior));
            assert_eq!(
                delta.0.as_deref().unwrap(),
                if resend {
                    std::slice::from_ref(&out)
                } else {
                    &[]
                }
            );
            delta.finish(&mut g);
            assert_eq!(g.ports[supplier].upper, Some(after));
            assert_eq!(
                g.ports[carrier].upper,
                (op == Arithmetic::Div).then_some(numeric)
            );
        }
    }

    #[test]
    fn a_shared_carrier_sends_once_after_many_new_edges() {
        let mut g = Graph::default();
        let shared = g.port();
        g.require(shared, Bound::scalar(Base::Int));
        let mut upper = g.start_upper::<true>();
        for _ in 0..64 {
            let other = g.port();
            g.before.push(shared, other);
            upper.changed(&g, shared);
        }
        assert_eq!(upper.seeds().unwrap(), [shared]);
    }

    #[test]
    fn added_edges_and_tightenings_match_a_fresh_pass_on_every_three_port_graph() {
        for mask in 0..512 {
            let mut g = Graph::default();
            for i in 0..3 {
                let id = g.port();
                g.before
                    .extend(id, (0..3).filter(|j| mask & (1 << (3 * i + j)) != 0));
            }
            g.require(0, Bound::scalar(Base::Float));
            g.require(1, Bound::scalar(Base::Rat));
            let mut upper = g.start_upper::<true>();
            assert!(upper.0.is_some());
            // Even an unchanged cap must cross a new edge.
            g.before.push(1, 2);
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
        g.before.push(target, source);
        let mut raw = Bound::scalar(Base::Rat);
        raw.scalars = raw.scalars.join(Union::atom(Base::Int));
        g.require(target, raw);
        let upper = g.start_upper::<true>();
        assert_eq!(g.ports[source].upper, Some(raw));
        upper.finish(&mut g);
        assert_eq!(g.ports[source].upper, Some(Bound::scalar(Base::Rat)));
    }
}
