//! Raw edges and visit marks for the module-wide display walk.
//! Never compute the transitive list of inherited product bounds here.
use super::*;

#[derive(Clone, Default)]
pub(super) struct Read {
    layout: String,
    display: Vec<Id>,
    debug: Vec<Id>,
    pub(super) visits: usize,
    pub(super) table: Vec<u8>,
}

fn port(g: &Graph, (i, p): (Id, &Port)) -> String {
    let shape = if let Some(Arrow {
        input,
        output,
        latent,
    }) = p.arrow
    {
        format!(".arrow {input} {output} {latent}")
    } else if let Some(&j) = g.lists.get(&i) {
        format!(".child {j}")
    } else if let Some((_, j)) = g.variants.get(&i) {
        format!(".child {j}")
    } else if let Some(fields) = g.products.get(&i) {
        let all: Vec<_> = fields.values().collect();
        let exposed: Vec<_> = fields
            .iter()
            .filter_map(|(key, v)| g.exposes(i, key).then_some(v))
            .collect();
        format!(".product {all:?} {exposed:?}")
    } else {
        ".atom".into()
    };
    let bounds = g.product_bounds.get(&i).map_or(&[][..], Vec::as_slice);
    let root = g
        .value_roots
        .get(i)
        .map_or("none".to_owned(), |x| format!("some {x}"));
    format!("⟨{shape}, {:?}, {bounds:?}, {root}⟩", p.before)
}

impl Read {
    pub(super) fn capture(
        g: &Graph,
        requests: &[(Id, Formatting)],
        visits: usize,
        table: &[[u8; 3]],
    ) -> Self {
        let roots = |what| {
            requests
                .iter()
                .filter_map(|&(i, r)| (r == what).then_some(i))
                .collect()
        };
        Self {
            layout: g
                .ports
                .iter()
                .enumerate()
                .map(|p| port(g, p))
                .collect::<Vec<_>>()
                .join(","),
            display: roots(Formatting::Display),
            debug: roots(Formatting::Debug),
            visits,
            table: table.as_flattened().to_vec(),
        }
    }

    pub(super) fn render(&self) -> String {
        format!(
            "#[{}], ⟨{:?}, {:?}⟩, {}, #{:?}",
            self.layout, self.display, self.debug, self.visits, self.table
        )
    }
}

// The reference intentionally repeats each positive leaf's search.
fn original(g: &Graph, requests: &[(Id, Formatting)], role: Formatting) -> Vec<Id> {
    let mut ids = BTreeSet::new();
    let roots = requests
        .iter()
        .filter_map(|&(i, r)| (role == r).then_some(i));
    g.interface(roots, |i, _| {
        if g.leaf(i) || g.ports[i].arrow.is_some() {
            ids.insert(i);
        }
    });
    ids.into_iter().collect()
}

pub(super) fn compare(g: &Graph, requests: &[(Id, Formatting)], marks: &[[u8; 3]]) {
    for (role, bit) in [(Formatting::Display, 1), (Formatting::Debug, 2)] {
        let reached: Vec<_> = marks
            .iter()
            .enumerate()
            .filter_map(|(i, [pos, neg, _])| {
                ((pos | neg) & bit != 0 && (g.leaf(i) || g.ports[i].arrow.is_some())).then_some(i)
            })
            .collect();
        assert_eq!(reached, original(g, requests, role));
    }
}

// The same product is reached positively through a bound, and
// negatively as an arrow input. Only the negative visit hides field 1.
// Looking back through a producer must not expose its arrow input.
pub(super) fn cyclic() {
    let mut g = Graph::default();
    let ids = (0..10)
        .map(|_| g.literal(Bound::scalar(Base::Int)))
        .collect::<Vec<_>>();
    let [p, a, b, r, s, h, k, hidden, tmp, list] = ids.try_into().unwrap();
    g.products
        .insert(p, [(Field::Index(0), a), (Field::Index(1), b)].into());
    g.required.entry(p).or_default().insert(Field::Index(0));
    g.lists.insert(list, r);
    g.ports[r].before.extend([s, s]);
    g.ports[s].before.extend([tmp, r]);
    g.ports[tmp].arrow = Some(Arrow {
        input: hidden,
        output: s,
        latent: 0,
    });
    g.product_bounds.insert(s, vec![p]);
    g.ports[h].arrow = Some(Arrow {
        input: p,
        output: k,
        latent: 0,
    });
    let requests = [
        (h, Formatting::Debug),
        (list, Formatting::Display),
        (list, Formatting::Display),
    ];
    g.resolve_weak_displays(&requests).unwrap();
    REPORT.with_borrow(|slot| {
        let runs = &slot.as_ref().unwrap().runs;
        let result = runs.last().unwrap();
        assert_eq!(result.display, [a, b, r]);
        assert_eq!(result.debug, [a, h, k]);
        assert_eq!(result.positions.table[tmp * 3 + 2], 1);
        assert_eq!(result.positions.table[hidden * 3], 0);
    });
}

#[test]
fn check_weak_displays_mixed_polarities() {
    // Allow shared sources, cycles and duplicates. These are raw
    // layout inputs. Most do not have a source-language spelling.
    let mut word = 65_537u32;
    let mut pick = |n: usize| {
        word = word.wrapping_mul(1664525).wrapping_add(1013904223);
        ((word >> 8) as usize) % n
    };
    for n in 1..=24 {
        for _ in 0..16 {
            let mut g = Graph::default();
            for _ in 0..n {
                g.port();
            }
            let mut roots = Vec::new();
            for i in 0..n {
                match pick(6) {
                    0 => {
                        g.ports[i].arrow = Some(Arrow {
                            input: pick(n),
                            output: pick(n),
                            latent: 0,
                        })
                    }
                    1 => {
                        g.lists.insert(i, pick(n));
                    }
                    2 => {
                        g.products.insert(
                            i,
                            [(Field::Index(0), pick(n)), (Field::Index(1), pick(n))].into(),
                        );
                        g.optional
                            .entry(i)
                            .or_default()
                            .insert(Field::Index(pick(2)));
                    }
                    _ => {}
                }
                for _ in 0..pick(4) {
                    g.ports[i].before.push(pick(n));
                }
                if pick(3) == 0 {
                    g.product_bounds.insert(i, vec![pick(n), pick(n)]);
                }
                if pick(2) == 0 {
                    g.value_roots.push(pick(n));
                }
                if pick(4) == 0 {
                    roots.push((i, Formatting::Debug));
                }
                if pick(3) == 0 {
                    roots.push((i, Formatting::Display));
                }
            }
            let before = (
                original(&g, &roots, Formatting::Display),
                original(&g, &roots, Formatting::Debug),
            );
            let actual = exposure::collect(&g, &roots);
            assert_eq!(actual, before);
            roots.reverse();
            assert_eq!(exposure::collect(&g, &roots), before);
        }
    }
}
