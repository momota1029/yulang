use super::*;

// Original ordered retain loop, with independent predecessor traversals
// and a fresh upper pass on every round.
fn reference(g: &mut Graph, probe: &mut Graph, writes: &mut Vec<Write>) -> usize {
    let mut visits = 0;
    let text = Bound::scalar(Base::Str);
    loop {
        probe.propagate_upper_bounds();
        let n = writes.len();
        writes.retain(|&(center, index, rhs, old, _)| {
            visits += 1;
            if probe.receiver_bound(index) == Bound::RANGE
                || probe.ports[index].upper == Some(Bound::RANGE)
                || probe.receiver_bound(center) == text
                || probe.ports[center].upper == Some(text)
            {
                for graph in [&mut *g, &mut *probe] {
                    if let Some(read) = old {
                        graph.annotate(read, text);
                    }
                    graph.require(index, Bound::RANGE);
                    graph.require(rhs, text);
                    graph.require(center, text);
                    graph.supply(center, text);
                }
                false
            } else {
                true
            }
        });
        if writes.is_empty() || writes.len() == n {
            return visits;
        }
    }
}

fn same(g: &Graph, old: &Graph) {
    assert_eq!(g.ports.len(), old.ports.len());
    for (i, (x, y)) in g.ports.iter().zip(old.ports.iter()).enumerate() {
        let state = |p: &Port| (p.lower, p.upper, p.annotated());
        assert_eq!(state(x), state(y), "port {i}");
    }
}

// Exercise the indexed phase even on small graphs that would otherwise
// entirely finish during the initial scans.
fn compare(mut g: Graph, force_index: bool) -> (usize, usize, bool, Vec<Write>) {
    let mut writes = std::mem::take(&mut g.indexed_writes);
    let mut old_writes = writes.clone();
    let mut probe = g.clone();
    let mut old = g.clone();
    let mut old_probe = probe.clone();
    let prior = reference(&mut old, &mut old_probe, &mut old_writes);
    let mut wave = Wave::new(&mut g, &mut probe);
    if force_index {
        wave.upper.close(wave.evidence);
        assert!(wave.upper.0.is_some());
        wave.indexed(&mut writes);
    } else {
        wave.run(&mut writes);
    }
    let observed = (wave.visits, prior, wave.indexed, writes);
    assert!(observed.3 == old_writes, "residual writes, including order");
    same(&g, &old);
    same(&probe, &old_probe);
    observed
}

fn chain(n: usize) -> Graph {
    let mut g = Graph::default();
    let mut prev = g.port();
    for _ in 0..n {
        let center = g.port();
        let key = g.port();
        g.write_element(center, key, prev, None);
        prev = center;
    }
    g.supply(prev, Bound::scalar(Base::Str));
    g
}

#[test]
fn backward_chain_visits_a_linear_number_of_writes() {
    for n in [32, 128, 512] {
        let (visits, prior, indexed, rest) = compare(chain(n), false);
        assert!(indexed && rest.is_empty());
        assert_eq!(prior, n * (n + 1) / 2);
        // Three prefix scans, then one indexed pass and one wake
        // per remaining write except the already forced last one.
        assert_eq!(visits, 5 * n - 10);
    }
}

#[test]
fn short_or_noncanonical_scans_keep_the_original_path() {
    let mut g = chain(48);
    g.indexed_writes.reverse();
    assert_eq!(compare(g, false).0, 48);
    assert!(!compare(chain(6), false).2);
    let mut g = chain(48);
    let port = g.port();
    let mut raw = Bound::scalar(Base::Rat);
    raw.scalars = raw.scalars.join(Union::atom(Base::Int));
    g.require(port, raw);
    let (visits, prior, indexed, _) = compare(g, false);
    assert!(!indexed);
    assert_eq!(visits, prior);
}

#[test]
fn mixed_cycles_aliases_replacements_and_overlapping_caps() {
    for seed in 1..=96u32 {
        let mut g = Graph::default();
        let count = 24;
        for _ in 0..count {
            g.port();
        }
        let mut state = seed;
        let mut pick = || {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            (state >> 16) as usize % count
        };
        for i in 0..count {
            if pick() < 16 {
                g.before.push(i, pick());
            }
            if pick() < 4 {
                g.before.push(i, pick());
            }
        }
        g.before.push(0, 1);
        g.before.push(1, 0);
        g.supply(0, Bound::scalar(Base::Str));
        g.supply(3, Bound::RANGE);
        g.supply(7, Bound::scalar(Base::Int));
        g.require(10, Bound::RANGE);
        g.require(16, Bound::scalar(Base::Str));
        for _ in 0..36 {
            let old = (pick() < 10).then(&mut pick);
            g.write_element(pick(), pick(), pick(), old);
        }
        compare(g, true);
    }
}

#[test]
fn a_cap_crosses_an_edge_after_a_direct_demand_but_text_is_visible_now() {
    let mut g = Graph::default();
    let force = g.literal(Bound::scalar(Base::Str));
    let key = g.port();
    let incoming = g.port();
    let old = g.port();
    let forwarded = g.port();
    let open = g.port();
    let another = g.port();
    let rhs = g.port();
    g.before.push(key, incoming);
    g.before.push(forwarded, old);
    // Propagating the range cap immediately would force the second
    // write. The third write first sends a conflicting direct cap to
    // incoming. It sees the text supplied to old by the first write.
    g.write_element(force, key, rhs, Some(old));
    g.write_element(open, incoming, rhs, None);
    g.write_element(forwarded, another, incoming, None);
    let (visits, _, _, rest) = compare(g, true);
    assert_eq!(visits, 4);
    assert_eq!(rest.len(), 1);
    assert_eq!(rest[0].0, open);
}
