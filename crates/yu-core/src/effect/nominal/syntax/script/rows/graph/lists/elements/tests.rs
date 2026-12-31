use super::*;

impl Graph {
    fn linear_wave(&mut self) -> Option<bool> {
        if self.elements.is_empty()
            || self.product_bounds.is_empty() && !self.ports.iter().any(|p| p.lower != Bound::NEVER)
        {
            return Some(true);
        }
        let inputs = self.element_inputs();
        for (source, key, item) in std::mem::take(&mut self.elements) {
            let mut lower = Bound::default();
            let mut open = false;
            let check_bounds = !self.product_bounds.is_empty()
                && key.as_ref().is_none_or(|k| k.declaration.is_none());
            let mut missing = false;
            visit(
                source,
                |i| &self.before[i],
                |i| {
                    lower = lower.join(self.ports[i].lower);
                    open |= self.ports[i].waiting(inputs.contains(&i));
                    if check_bounds && let Some(bounds) = self.product_bounds.get(&i) {
                        missing |= bounds.iter().any(|&id| self.missing_element_method(id));
                    }
                },
            );
            if missing {
                return Some(false);
            }
            if key.is_some() {
                if !open
                    && lower != Bound::NEVER
                    && !lower.scalars.contains(Base::Str)
                    && !self.fixed_receiver(lower, key.as_ref())
                {
                    return Some(false);
                }
                self.elements.push((source, key, item));
            } else if !open && lower == Bound::RANGE {
                if self.ports[item].arrow.is_some()
                    || self.products.contains_key(&item)
                    || self.lists.contains_key(&item)
                    || self.variants.contains_key(&item)
                {
                    return None;
                }
                self.ports[item].lower = self.ports[item].lower.join(Bound::scalar(Base::Int));
            } else if !open
                && lower != Bound::NEVER
                && !lower.range
                && !lower.scalars.contains(Base::Str)
            {
                // In this catalog the only scalar traversal is range.
                // Leave str to §3c.1's still unprojected string iterator.
                return Some(false);
            } else {
                self.elements.push((source, None, item));
            }
        }
        Some(true)
    }
}

fn index(port: Id) -> Selector {
    Selector {
        collection: false,
        explicit: false,
        consumed: Box::default(),
        member: None,
        port,
        rows: vec![],
        declaration: None,
    }
}

fn check(mut g: Graph) -> Option<bool> {
    let mut reference = g.clone();
    let expected = reference.linear_wave();
    let actual = g.scalar_wave();
    assert_eq!(actual, expected);
    for (x, y) in g.ports.iter().zip(reference.ports.iter()) {
        assert_eq!(x.lower, y.lower);
    }
    let demands = |g: &Graph| {
        g.elements
            .iter()
            .map(|(s, k, t)| (*s, k.as_ref().map(|k| k.port), *t))
            .collect::<Vec<_>>()
    };
    assert_eq!(demands(&g), demands(&reference));
    actual
}

#[test]
fn empty_dense_graph_retains_every_request() {
    let mut g = Graph::default();
    let ports: Vec<_> = (0..64).map(|_| g.port()).collect();
    for &i in &ports {
        for &j in &ports {
            g.before.push(i, j);
        }
        g.elements.push((i, Some(index(i)), i));
        g.elements.push((i, None, i));
    }
    assert_eq!(check(g), Some(true));
}

#[test]
fn an_unchanged_int_supply_needs_no_mark_for_later_consumers() {
    let mut g = Graph::default();
    let range = g.literal(Bound::RANGE);
    let item = g.literal(Bound::scalar(Base::Int));
    g.ports[item].set_annotated(true);
    let later = g.port();
    g.before.push(later, item);
    g.elements.push((range, None, item));
    g.elements.push((later, Some(index(item)), item));
    assert_eq!(check(g), Some(false));
}

#[test]
fn only_earlier_range_projections_may_affect_a_later_index() {
    for annotated in [true, false] {
        for reverse in [false, true] {
            let mut g = Graph::default();
            let range = g.literal(Bound::RANGE);
            let item = g.port();
            g.ports[item].set_annotated(annotated);
            let x = g.port();
            let y = g.port();
            g.before.push(x, item);
            g.before.push(x, y);
            g.before.push(y, x);
            let out = g.port();
            g.elements.push((range, None, item));
            g.elements.push((y, Some(index(x)), out));
            if reverse {
                g.elements.reverse();
            }
            assert_eq!(check(g), Some(!annotated || reverse));
        }
    }
}

#[test]
fn ordered_actions_match_dynamic_scans_on_cycles_and_shared_items() {
    for bits in 0..8192 {
        let mut g = Graph::default();
        let r = g.literal(Bound::RANGE);
        let x = g.port();
        let y = g.port();
        let z = g.port();
        let t = g.literal(Bound::scalar(if bits & 64 != 0 {
            Base::Str
        } else {
            Base::Int
        }));
        for (k, (a, b)) in [(x, r), (y, x), (z, y), (x, z), (y, r), (z, t)]
            .into_iter()
            .enumerate()
        {
            if bits & (1 << k) != 0 {
                g.before.push(a, b);
            }
        }
        g.ports[x].set_annotated(bits & 128 != 0);
        g.ports[y].set_annotated(bits & 256 != 0);
        g.ports[z].set_dividing(bits & 512 != 0);
        if bits & 1024 != 0 {
            let p = g.port();
            g.product(p, [(Field::Index(0), x)].into(), true);
            g.product_bounds.entry(z).or_default().push(p);
        }
        g.elements.push((r, None, x));
        g.elements.push((x, None, y));
        g.elements
            .push((y, (bits & 2048 != 0).then(|| index(t)), x));
        g.elements.push((z, Some(index(t)), y));
        if bits & 4096 != 0 {
            g.elements.reverse();
        }
        check(g);
    }
}

#[test]
fn all_prefixes_of_a_chain_share_one_edge_pass() {
    let mut g = Graph::default();
    let root = g.literal(Bound::RANGE);
    let mut prev = root;
    let n = 8192;
    for _ in 0..n {
        let next = g.port();
        g.before.push(next, prev);
        prev = next;
    }
    let mut table = Cones::default();
    for i in (root..=prev).rev() {
        let bound = read(
            &g,
            &mut table,
            i,
            |i| g.ports[i].lower,
            |x, y| *x = x.join(y),
        );
        assert_eq!(bound, Bound::RANGE);
    }
    assert_eq!(table.edges, n);
}
