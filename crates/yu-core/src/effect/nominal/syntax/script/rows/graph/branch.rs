//! ValueCheckpoint.Trail.restore and nested. The aligned graph stays in
//! place. One branch owns the writes made after the structural cut.
use super::*;
use smallvec::SmallVec;

// Permanent solves use (). No journal pointer or mode bit on Graph.
pub(super) trait Writes {
    fn cap(&mut self, i: Id, old: Option<Bound>);
    fn output(&mut self, g: &Graph, i: Id);

    #[inline]
    fn demand(&mut self, g: &mut Graph, i: Id, b: Bound) {
        let old = g.ports[i].upper;
        g.require(i, b);
        if g.ports[i].upper != old {
            self.cap(i, old);
        }
    }

    #[inline]
    fn request(&mut self, g: &mut Graph, i: Id, out: Id, op: Arithmetic) {
        if op == Arithmetic::Div && !g.ports[out].dividing() {
            self.output(g, out);
        }
        g.request(i, out, op);
    }
}

impl Writes for () {
    #[inline]
    fn cap(&mut self, _: Id, _: Option<Bound>) {}
    #[inline]
    fn output(&mut self, _: &Graph, _: Id) {}
}

#[derive(Default)]
pub(super) struct Branch {
    pub(super) caps: Caps,
    outputs: SmallVec<[(Id, Bound, bool, usize); 2]>,
}

impl Writes for Branch {
    fn cap(&mut self, i: Id, old: Option<Bound>) {
        self.caps.0.push((i, old));
    }

    fn output(&mut self, g: &Graph, i: Id) {
        let p = &g.ports[i];
        self.outputs
            .push((i, p.lower, p.dividing(), g.before[i].len()));
    }
}

impl Branch {
    // During operator resolution only output floors, division flags
    // and row tails can change independently of upper propagation.
    pub(super) fn discard(self, g: &mut Graph) {
        for (i, lower, dividing, n) in self.outputs.into_iter().rev() {
            let p = &mut g.ports[i];
            p.lower = lower;
            p.set_dividing(dividing);
            debug_assert!(g.before[i].len() >= n);
            g.before.truncate(i, n);
        }
        for (i, old) in self.caps.0.into_iter().rev() {
            g.ports[i].upper = old;
        }
    }
}

#[derive(Default)]
pub(super) struct Caps(SmallVec<[(Id, Option<Bound>); 4]>);

impl Caps {
    // Each exchange restores the previous value and saves its successor.
    // Reading this same array forward now replays even repeated writes.
    pub(super) fn detach(&mut self, g: &mut Graph) {
        for (i, old) in self.0.iter_mut().rev() {
            std::mem::swap(&mut g.ports[*i].upper, old);
        }
    }

    pub(super) fn install(self, g: &mut Graph) {
        for (i, upper) in self.0 {
            g.ports[i].upper = upper;
        }
    }

    #[cfg(test)]
    pub(super) fn last(&self, i: Id) -> Option<Option<Bound>> {
        self.0.iter().rev().find(|(id, _)| *id == i).map(|p| p.1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn caps(g: &Graph) -> Vec<Option<Bound>> {
        g.ports.iter().map(|p| p.upper).collect()
    }

    #[test]
    fn nested_trials_restore_the_previous_cut_and_replay_in_order() {
        let mut g = Graph::default();
        let i = g.port();
        let j = g.port();
        g.before.push(i, j);
        g.before.push(j, i);
        let start = caps(&g);

        let mut outer = Branch::default();
        outer.demand(&mut g, i, Bound::scalar(Base::Float));
        g.path_bounds_with::<false>(&mut outer);
        let parent = caps(&g);
        let mut inner = Branch::default();
        inner.demand(&mut g, i, Bound::scalar(Base::Rat));
        inner.demand(&mut g, i, Bound::scalar(Base::Int));
        inner.demand(&mut g, i, Bound::scalar(Base::Int));
        g.path_bounds_with::<false>(&mut inner);
        let end = caps(&g);
        assert_eq!(inner.caps.0.len(), 3);
        assert_eq!(end, vec![Some(Bound::scalar(Base::Int)); 2]);
        inner.caps.detach(&mut g);
        assert_eq!(caps(&g), parent);
        outer.caps.detach(&mut g);
        assert_eq!(caps(&g), start);
        outer.caps.install(&mut g);
        assert_eq!(caps(&g), parent);
        inner.caps.install(&mut g);
        assert_eq!(caps(&g), end);
    }

    #[test]
    fn only_strict_changes_enter_the_trail_across_sparse_and_raw_passes() {
        for raw in [false, true] {
            let mut g = Graph::default();
            for _ in 0..4097 {
                g.port();
            }
            let bound = if raw {
                Bound {
                    scalars: Union::atom(Base::Int).join(Union::atom(Base::Rat)),
                    ..Bound::NEVER
                }
            } else {
                Bound::scalar(Base::Int)
            };
            g.require(4096, bound);
            g.before.push(4096, 0);
            let mut trial = Branch::default();
            let mut upper = g.path_bounds_with::<true>(&mut trial);
            assert_eq!(upper.0.is_some(), !raw);
            assert_eq!(trial.caps.0.as_slice(), [(0, None)]);
            g.before.push(0, 63);
            upper.changed(&g, 0);
            upper.finish_with(&mut g, &mut trial);
            assert!(g.ports[63].upper.is_some());
            trial.discard(&mut g);
            assert_eq!(g.ports[0].upper, None);
            assert_eq!(g.ports[63].upper, None);
            assert_eq!(g.ports[4096].upper, Some(bound));
        }
    }

    #[test]
    fn repeated_division_outputs_restore_the_exact_row_even_when_the_cap_is_fixed() {
        let mut g = Graph::default();
        let a = g.literal(Bound::scalar(Base::Int));
        let b = g.literal(Bound::scalar(Base::Int));
        let out = g.port();
        g.before.push(out, a);
        g.require(out, Bound::scalar(Base::Float));
        g.request(a, out, Arithmetic::Div);
        g.request(b, out, Arithmetic::Div);
        let mut trial = Branch::default();
        let mut upper = UpperDelta::default();
        assert_eq!(g.resolve_operators_with(&mut upper, &mut trial), Some(true));
        upper.finish_with(&mut g, &mut trial);
        assert!(g.before[out].len() > 1);
        assert_eq!(g.ports[out].lower, Bound::scalar(Base::Rat));
        assert!(!g.ports[out].dividing());
        trial.discard(&mut g);
        assert_eq!(&g.before[out], &[a]);
        assert_eq!(g.ports[out].upper, Some(Bound::scalar(Base::Float)));
        assert!(g.ports[out].dividing());
        assert_eq!(g.ports[out].lower, Bound::NEVER);
        assert_eq!(g.ports[b].upper, None);
    }
}
