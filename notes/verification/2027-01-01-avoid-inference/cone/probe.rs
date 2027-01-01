#[derive(Clone, Copy, Default)]
struct Seed {
    owner: Id,
    initial: bool,
    merged: bool,
}
impl Seed {
    fn marked(self) -> bool {
        self.initial || self.merged
    }
}

#[derive(Default)]
struct Count {
    starts: usize,
    first: usize,
    children: usize,
    done: usize,
    resume: usize,
}

impl<V: Borrow<(Head, Id)>> Classes<V> {
    pub(super) fn acyclic(&self) -> Option<()> {
        static VERIFY: std::sync::Once = std::sync::Once::new();
        VERIFY.call_once(verify_cone);
        let (answer, counts) = self.compare_cone();
        crate::cone_record(counts);
        answer
    }

    fn compare_cone(&self) -> (Option<()>, [usize; WIDTH]) {
        let mut live = 0;
        let mut eligible = 0;
        let mut seeds = 0;
        let mut candidates = 0;
        let mut initial = 0;
        // Validate the singleton invariant separately from measured lookups.
        let mut members = vec![0; self.shape.len()];
        for (i, _) in self.parent.iter().enumerate() {
            if let Some(slot) = self.slot(i) {
                members[slot] += 1;
                if !self.audit[slot].marked() {
                    assert_eq!(i, self.audit[slot].owner);
                }
            }
        }
        for (i, &head) in self.shape.iter().enumerate() {
            if matches!(head, Shape::Unknown) {
                assert_eq!(members[i], 0);
                continue;
            }
            assert_ne!(members[i], 0);
            let seed = self.audit[i];
            let marked = seed.marked();
            if !marked {
                assert_eq!(members[i], 1);
                assert!(match head {
                    Shape::Arrow(a, b) => a < seed.owner && b < seed.owner,
                    Shape::List(a) => a < seed.owner,
                    Shape::Variant(k) => self.variants[k].borrow().1 < seed.owner,
                    _ => false,
                });
            }
            live += 1;
            seeds += marked as usize;
            initial += seed.initial as usize;
            if !matches!(head, Shape::Product(None)) {
                eligible += 1;
                candidates += marked as usize;
            }
        }
        let mut old = Count::default();
        let mut new = Count::default();
        let before = self.walk(false, &mut old);
        let after = if candidates == 0 { Some(()) } else { self.walk(true, &mut new) };
        assert_eq!(before, after, "occurs check differs");
        if before.is_some() {
            assert_eq!(old.first, eligible);
            assert!(new.first >= candidates && new.first <= old.first);
            assert!(new.children <= old.children);
            assert_eq!(old.first, old.done);
            assert_eq!(new.first, new.done);
        }
        let skipped = if candidates == 0 { self.shape.len() } else { 0 };
        (before, [
            1, before.is_none() as usize, self.shape.len(), live, eligible,
            seeds, candidates, initial, seeds - initial, (candidates == 0) as usize, skipped,
            old.starts, new.starts, old.first, new.first, old.children, new.children,
            old.done, new.done, old.resume, new.resume, (before == after) as usize,
        ])
    }
}

fn verify_cone() {
    // ORACLE
    let mut pairs = vec![(0, 0)];
    for i in 0..4 {
        for j in 0..4 {
            if i != j {
                pairs.push((i, j));
            }
        }
    }
    let build = |lists: Vec<(usize, usize)>| {
        Classes::seeded(
            Arrows { len: 4, entries: &[] },
            &PortMap::default(), lists.into_iter(), &PortMap::default(),
        )
    };
    let mut checks = 0;
    let mut rejects = 0;
    for code in 0..5usize.pow(4) {
        let children = std::array::from_fn(|i| (code / 5usize.pow(i as u32) % 5).checked_sub(1));
        let seed = build(children.iter().enumerate().filter_map(|(i,c)| Some((i, (*c)?))).collect());
        for &a in &pairs {
            for &b in &pairs {
                let (_, cycle) = dense(&children, [a,b]);
                let mut graph = seed.clone();
                graph.begin_readers([a].into_iter()).unwrap();
                graph.close_readers(&mut [b].into(), |_, _, _| {}).unwrap();
                graph.compress();
                assert_eq!(graph.compare_cone().0.is_none(), cycle, "{code} {a:?} {b:?}");
                rejects += cycle as usize;
                checks += 1;
            }
        }
    }
    // Two different constructor heads sharing one root create an isolated conflict.
    let clash = build(vec![(3, 0), (3, 1)]);
    assert!(matches!(clash.shape[0], Shape::Conflict));
    assert!(clash.compare_cone().0.is_none());
    eprintln!("dense checks={checks} rejected={rejects} isolated_conflict=1");
}
