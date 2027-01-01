//! FieldWitnesses.Run.exact. A second independent reader covers the
//! one place where a single reader cannot contribute (its own port).
use super::*;

impl Width {
    pub(super) fn projectable_inputs(&self, g: &mut Graph) {
        if g.field_reads.is_empty() || self.before.is_empty() {
            return;
        }
        let mut fixed = PortSet::default();
        let mut todo: Vec<_> = g
            .required
            .keys()
            .copied()
            .filter(|i| !g.field_reads.contains_key(i))
            .collect();
        while let Some(i) = todo.pop() {
            if fixed.insert(i) {
                todo.extend(self.before.get(&i).into_iter().flatten().copied());
            }
        }
        let origins = self.origins_of_reads(g, &fixed, &mut todo, g.ports.len(), || {});
        #[cfg(test)]
        {
            let reference = self.origins_of_reads(g, &fixed, &mut todo, usize::MAX, || {});
            assert_eq!(origins, reference);
        }
        g.field_reads.extend(origins);
    }

    fn origins_of_reads(
        &self,
        g: &Graph,
        fixed: &PortSet,
        todo: &mut Vec<Id>,
        mut budget: usize,
        mut visit: impl FnMut(),
    ) -> PortMap<defaults::FieldReads> {
        let mut origins: PortMap<defaults::FieldReads> = PortMap::default();
        let mut last = PortMap::default();
        let mut groups = HashMap::new();
        let mut witnesses = PortMap::<Witnesses>::default();
        for (&source, sites) in &g.field_reads {
            // Switch only between completed source walks. The prefix
            // costs at most a graph's worth of work plus one final walk.
            // Do not retain a table per field on wide records.
            let bit = if budget != 0 {
                0
            } else if groups.len() < u64::BITS as usize {
                let next = 1u64 << groups.len();
                *groups.entry(sites.as_ref()).or_insert(next)
            } else {
                groups.get(sites.as_ref()).copied().unwrap_or(0)
            };
            todo.push(source);
            while let Some(i) = todo.pop() {
                budget = budget.saturating_sub(1);
                if fixed.contains(&i)
                    || g.provided.contains(&i)
                    || last.insert(i, source) == Some(source)
                    || bit != 0 && !witnesses.entry(i).or_default().accept(bit)
                {
                    continue;
                }
                visit();
                if i != source {
                    origins
                        .entry(i)
                        .and_modify(|old| {
                            if Arc::ptr_eq(old, sites) {
                                return;
                            }
                            let fields = Arc::make_mut(old);
                            for (key, site) in sites.iter() {
                                fields
                                    .entry(key.clone())
                                    .and_modify(|common| common.intersect(site))
                                    .or_insert_with(|| site.clone());
                            }
                        })
                        .or_insert_with(|| sites.clone());
                }
                todo.extend(self.before.get(&i).into_iter().flatten().copied());
            }
        }
        origins
    }
}

#[derive(Default)]
struct Witnesses {
    one: u64,
    two: u64,
}

impl Witnesses {
    // The source stamp excludes a second path from the same reader.
    fn accept(&mut self, bit: u64) -> bool {
        if self.two & bit != 0 {
            return false;
        }
        self.two |= self.one & bit;
        self.one |= bit;
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reads(g: &Graph, edges: &Width, budget: usize) -> (PortMap<defaults::FieldReads>, usize) {
        let mut n = 0;
        let origins =
            edges.origins_of_reads(g, &PortSet::default(), &mut Vec::new(), budget, || n += 1);
        (origins, n)
    }

    fn read(g: &mut Graph, port: Id, name: &str, owners: &[&str]) {
        let scope = text::FieldScope::for_test(owners);
        g.field_reads.insert(
            port,
            Arc::new([(Field::Name(name.to_string()), scope)].into()),
        );
    }

    #[test]
    fn distinct_readers_reach_themselves_only_through_each_other() {
        for n in [4, 32, 256, 1024] {
            let mut g = Graph::default();
            let mut width = Width::default();
            for i in 0..n {
                g.port();
                read(&mut g, i, "x", &["owner"]);
                width.before.insert(i, [(i + 1) % n, (i + 1) % n].into());
            }
            let (actual, visits) = reads(&g, &width, n);
            assert_eq!(actual, g.field_reads);
            assert_eq!(visits, 3 * n);
            if n <= 256 {
                let (old, direct) = reads(&g, &width, usize::MAX);
                assert_eq!(actual, old);
                assert_eq!(direct, n * n);
            }
        }
    }

    #[test]
    fn a_diamond_is_one_origin_and_visibility_is_part_of_the_key() {
        let mut g = Graph::default();
        let mut width = Width::default();
        for _ in 0..8 {
            g.port();
        }
        width.before.insert(0, [1, 2].into());
        for i in [1, 2, 4, 5, 6] {
            width.before.entry(i).or_default().push(3);
        }
        width.before.entry(3).or_default().push(0);
        read(&mut g, 0, "a", &["x", "y"]);
        assert!(!reads(&g, &width, 0).0.contains_key(&0));
        for i in [4, 5] {
            read(&mut g, i, "a", &["x", "y"]);
        }
        read(&mut g, 6, "a", &["y", "z"]);
        let actual = reads(&g, &width, 0).0;
        assert_eq!(actual, reads(&g, &width, usize::MAX).0);
        let scope = &actual[&0][&Field::Name("a".into())];
        assert!(scope.permits("y") && !scope.permits("x") && !scope.permits("z"));
    }

    #[test]
    fn more_than_a_word_of_different_reads_and_fixed_barriers() {
        let mut g = Graph::default();
        let mut width = Width::default();
        let root = g.port();
        let fixed = g.port();
        let supplied = g.port();
        g.provided.insert(supplied);
        width.before.insert(root, [fixed, supplied].into());
        for i in 0..256 {
            let source = g.port();
            read(&mut g, source, &format!("f{}", i % 80), &[]);
            width.before.entry(source).or_default().push(root);
        }
        let fixed: PortSet = [fixed].into_iter().collect();
        let run = |budget| width.origins_of_reads(&g, &fixed, &mut Vec::new(), budget, || {});
        let actual = run(0);
        assert_eq!(actual, run(usize::MAX));
        assert_eq!(actual.len(), 1);
        assert_eq!(actual[&root].len(), 80);
    }
}
