//! BoundSupport. A bit permits a read of the current port, never the
//! reuse of an old bound. A rollback may leave extra bits. A fresh
//! component starts empty even when it reuses the storage of the ports.
use super::*;

#[derive(Clone, Copy, Default)]
struct Block {
    caps: u64,
    positive: u64,
    annotations: u64,
}

#[derive(Clone, Default)]
pub(super) struct Support {
    first: Block,
    rest: Vec<Block>,
}

impl Support {
    #[inline]
    fn block(&mut self, i: Id) -> &mut Block {
        let index = i / 64;
        if index == 0 {
            return &mut self.first;
        }
        if self.rest.len() < index {
            self.rest.resize(index, Block::default());
        }
        &mut self.rest[index - 1]
    }

    #[inline]
    pub(super) fn cap(&mut self, i: Id) {
        self.block(i).caps |= 1 << (i % 64);
    }

    #[inline]
    pub(super) fn supply(&mut self, i: Id) {
        self.block(i).positive |= 1 << (i % 64);
    }

    #[inline]
    pub(super) fn annotate(&mut self, i: Id) {
        self.block(i).annotations |= 1 << (i % 64);
    }

    // Keep the old order for both the cold stack and the first error.
    fn indices(&self, len: usize, bits: impl Fn(&Block) -> u64) -> impl Iterator<Item = Id> {
        std::iter::once(&self.first)
            .chain(&self.rest)
            .enumerate()
            .flat_map(move |(index, block)| {
                let mut word = bits(block);
                std::iter::from_fn(move || {
                    if word == 0 {
                        return None;
                    }
                    let pos = word.trailing_zeros() as usize;
                    word &= word - 1;
                    Some(index * 64 + pos)
                })
            })
            .take_while(move |&i| i < len)
    }

    pub(super) fn annotations(&self, len: usize) -> impl Iterator<Item = Id> {
        self.indices(len, |b| b.annotations)
    }
}

impl Graph {
    pub(super) fn capped_ports(&self) -> impl Iterator<Item = (Id, &Port)> {
        self.bound_support
            .indices(self.ports.len(), |b| b.caps)
            .map(|i| (i, &self.ports[i]))
    }

    // An annotation supplies its declared type, including top.
    pub(super) fn positive_ports(&self) -> impl Iterator<Item = (Id, &Port)> {
        self.bound_support
            .indices(self.ports.len(), |b| b.positive | b.annotations)
            .map(|i| (i, &self.ports[i]))
    }

    // SignedSupport.first_failure. Never use this intersection as
    // the seed of upper propagation: demands cross empty ports too.
    pub(super) fn opposed_ports(&self) -> impl Iterator<Item = (Id, &Port)> {
        self.bound_support
            .indices(self.ports.len(), |b| b.caps & (b.positive | b.annotations))
            .map(|i| (i, &self.ports[i]))
    }

    #[cfg(test)]
    pub(super) fn assert_support(&self) {
        let supplied = |(i, p): (Id, &Port)| (p.top() || p.lower != Bound::NEVER).then_some(i);
        let failed = |(i, p): (Id, &Port)| {
            ((p.top() && p.upper.is_some()) || !p.accepts_lower()).then_some(i)
        };
        let all = || self.ports.iter().enumerate();
        assert!(
            self.positive_ports()
                .filter_map(supplied)
                .eq(all().filter_map(supplied))
        );
        assert!(
            self.opposed_ports()
                .filter_map(failed)
                .eq(all().filter_map(failed))
        );
        assert!(
            self.capped_ports()
                .filter_map(|(i, p)| p.upper.map(|_| i))
                .eq(self
                    .ports
                    .iter()
                    .enumerate()
                    .filter_map(|(i, p)| p.upper.map(|_| i)))
        );
        assert!(
            self.bound_support
                .annotations(self.ports.len())
                .filter(|&i| self.ports[i].annotated())
                .eq(self
                    .ports
                    .iter()
                    .enumerate()
                    .filter_map(|(i, p)| p.annotated().then_some(i)))
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn support_covers_new_caps_after_a_fork_and_a_rollback() {
        let mut g = Graph::default();
        for _ in 0..259 {
            g.port();
        }
        let int = Bound::scalar(Base::Int);
        for i in [255, 128, 0, 64, 63, 127, 128] {
            g.require(i, int);
        }
        g.annotate_top(256);
        g.annotate(62, int);
        let copy = g.forced_value(63);
        g.before.push(128, 129);
        g.before.push(129, 130);
        let mut child = g.snapshot();
        child.propagate_upper_bounds();
        child.assert_support();
        g.assert_support();
        assert_eq!(child.ports[130].upper, Some(int));
        assert_eq!(g.ports[130].upper, None);
        assert_eq!(child.ports[copy].upper, Some(int));
        child.ports.truncate(128);
        child.assert_support();
        for _ in 0..140 {
            child.port();
        }
        child.assert_support();
        assert!(child.ports[256].upper.is_none());
        assert!(!child.ports[256].annotated());
    }

    #[test]
    fn demands_cross_empty_ports_but_only_suppliers_can_fail() {
        for n in [63, 64, 65, 1024, 4096] {
            let mut g = Graph::default();
            for i in 0..n {
                g.port();
                if i > 0 {
                    g.before.push(i, i - 1);
                }
            }
            g.supply(0, Bound::scalar(Base::Str));
            g.require(n - 1, Bound::scalar(Base::Int));
            assert_eq!(g.opposed_ports().count(), 0);
            g.propagate_upper_bounds();
            assert_eq!(g.capped_ports().count(), n);
            assert_eq!(g.opposed_ports().map(|(i, _)| i).collect::<Vec<_>>(), [0]);
            assert_eq!(g.check_bounds(), Some(false));

            // A restored port and a reused index can retain old marks.
            g.ports[0].lower = Bound::NEVER;
            g.ports.truncate(n - 1);
            let last = g.literal(Bound::scalar(Base::Str));
            assert_eq!(last, n - 1);
            assert_eq!(g.check_bounds(), Some(true));
        }
    }

    #[test]
    fn the_first_conflict_precedes_every_annotation_cut() {
        let mut g = Graph::default();
        for _ in 0..260 {
            g.port();
        }
        let int = Bound::scalar(Base::Int);
        g.annotate_top(193);
        g.require(193, int);
        g.supply(63, Bound::scalar(Base::Str));
        g.require(63, int);
        // Only the earlier conflict reports a pinned list element.
        g.ports[63].set_list_pin(true);
        g.annotate(5, int);
        g.before.push(5, 3);
        // This annotation has never had an upper bound.
        g.annotate_top(256);
        g.before.push(256, 202);
        assert_eq!(g.check_bounds(), Some(false));
        assert!(matches!(g.product_error.take(), Some(ProductError::Type)));
        assert_eq!(&g.before[5], &[3]);
        assert_eq!(&g.before[256], &[202]);
        g.ports[63].upper = None;
        assert_eq!(g.check_bounds(), Some(false));
        assert!(g.product_error.is_none());
        assert_eq!(&g.before[5], &[3]);
        assert_eq!(&g.before[256], &[202]);
        g.ports[193].upper = None;
        assert_eq!(g.check_bounds(), Some(true));
        assert!(g.before[5].is_empty());
        assert!(g.before[256].is_empty());
    }
}
