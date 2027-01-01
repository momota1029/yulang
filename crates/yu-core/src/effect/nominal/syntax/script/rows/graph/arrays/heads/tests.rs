use super::*;

#[test]
fn a_literal_reaches_an_unlabelled_successor() {
    let mut g = Graph::default();
    let from = g.port();
    let to = g.port();
    g.containers.insert(from, Container::Literal);
    assert!(g.resolve_families(vec![(from, to)], vec![0, 0]));
    assert_eq!(g.containers.get(&to), Some(&Container::Literal));
    assert!(!g.ports[to].sequence.required());
}

#[test]
fn an_indexed_input_needs_transfers_even_without_a_family_tag() {
    let mut g = Graph::default();
    let input = g.port();
    assert!(!g.needs_family_edges());
    g.indexed_inputs.entry(input).or_default();
    assert!(g.needs_family_edges());
}

#[test]
fn stale_slots_are_not_membership_evidence() {
    let mut support = Support::new(vec![0, Id::MAX, 0, 1, 1, 3], 0);
    for (i, key) in [1, 3, 2, 5, 4096, 0].into_iter().enumerate() {
        assert_eq!(support.find(key), None);
        assert_eq!(support.intern(key), i);
        assert_eq!(support.find(key), Some(i));
        assert_eq!(support.intern(key), i);
    }
    assert_eq!(support.heads.len(), 6);
    assert_eq!(support.find(4), None);
}

type Relation = [[bool; 3]; 3];

fn close(mut matrix: Relation) -> Relation {
    for i in 0..3 {
        matrix[i][i] = true;
    }
    for k in 0..3 {
        for i in 0..3 {
            for j in 0..3 {
                matrix[i][j] |= matrix[i][k] && matrix[k][j];
            }
        }
    }
    matrix
}

#[derive(Debug, PartialEq, Eq, Default)]
struct Observations {
    head: [Option<Container>; 3],
    array: [bool; 3],
    supplied: [bool; 3],
}

// Derive the observable facts by transitive closure, with no ranks,
// queues, or port renumbering in common with the implementation.
fn expected(
    input: [Option<Container>; 3],
    edge: Relation,
    domains: [bool; 3],
    readers: [bool; 3],
) -> Option<Observations> {
    use Container::*;
    let mut obs = Observations::default();
    let path = close(edge);
    let related = close(std::array::from_fn(|i| {
        std::array::from_fn(|j| edge[i][j] || edge[j][i])
    }));
    let mut seeds = input;
    for i in 0..3 {
        if let Some(k) = (0..3).find_map(|j| input[j].filter(|k| related[i][j] && k.numeric())) {
            if readers[i] || input[i].is_some_and(|kind| kind != k) {
                return None;
            }
            obs.head[i] = Some(k);
            continue;
        }
        let array = (0..3).any(|j| path[i][j] && input[j] == Some(Array));
        let list = (0..3).any(|j| path[i][j] && (readers[j] || input[j] == Some(List)));
        obs.array[i] = array;
        obs.head[i] = if array {
            Some(Array)
        } else {
            list.then_some(List)
        };
        if domains[i]
            && input[i].is_none()
            && (readers[i]
                || (edge[i].contains(&true) && ((0..3).all(|j| !edge[j][i]) || (list && !array))))
        {
            seeds[i] = Some(if array { Array } else { List });
        }
    }
    for i in 0..3 {
        if obs.head[i].is_some_and(Container::numeric) {
            continue;
        }
        let mut seen: Option<Container> = None;
        for j in 0..3 {
            if path[j][i]
                && let Some(k) = seeds[j]
            {
                obs.supplied[i] |= input[j] == Some(List);
                seen = Some(match seen {
                    None => k,
                    Some(prev) => prev.join(k)?,
                });
            }
        }
        if let Some(lower) = seen {
            if obs.head[i].is_some_and(|upper| !upper.accepts(lower)) {
                return None;
            }
            obs.head[i] = Some(lower);
        }
    }
    Some(obs)
}

#[test]
fn every_three_port_graph_and_assignment_of_seeds_with_rotating_domains_and_readers() {
    use Container::*;
    let kinds = [
        None,
        Some(List),
        Some(Literal),
        Some(Array),
        Some(Vector),
        Some(Matrix),
    ];
    let pairs = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)];
    let text: Arc<str> = "1".into();
    let header = Arc::new(yu_syntax::scan_header(text.clone()));
    let parsed = yu_syntax::parse_file(text, header, Arc::default());
    let site = Node::new_root(parsed.green().clone());
    for n in 0usize..216 {
        let input = [1, 6, 36].map(|stride| kinds[(n / stride) % 6]);
        for mask in 0usize..64 {
            let mut g = Graph::default();
            let mut edge = [[false; 3]; 3];
            let mut edges = Vec::new();
            for (bit, (a, b)) in pairs.into_iter().enumerate() {
                if mask & (1 << bit) != 0 {
                    edge[a][b] = true;
                    edges.push((a, b));
                }
            }
            let flags = n * 19 + mask * 37;
            let domains = [1, 2, 4].map(|bit| flags & bit != 0);
            let readers = [8, 16, 32].map(|bit| flags & bit != 0);
            for i in 0..3 {
                assert_eq!(g.port(), i);
                if let Some(k) = input[i] {
                    g.containers.insert(i, k);
                }
                if readers[i] {
                    g.sequence_consumers.insert(i);
                }
                g.sequence_cell(i, i, &site);
            }
            for i in 0..3 {
                if domains[i] {
                    let latent = g.row();
                    g.arrow(i, (i + 1) % 3, latent);
                }
            }
            // With just the implicit list interface, no transfer is
            // needed and the original sparse map is kept.
            let model = if input.iter().flatten().all(|k| *k == List) {
                Some(Observations {
                    head: input,
                    ..Default::default()
                })
            } else {
                expected(input, edge, domains, readers)
            };
            assert_eq!(
                g.needs_family_edges(),
                input.iter().flatten().any(|k| *k != List)
            );
            let actual = g
                .resolve_families(edges, vec![1, Id::MAX, 0])
                .then(|| Observations {
                    head: std::array::from_fn(|i| g.containers.get(&i).copied()),
                    array: std::array::from_fn(|i| g.ports[i].sequence.required()),
                    supplied: std::array::from_fn(|i| g.sequence_cells[i].supplied_list),
                });
            assert_eq!(actual, model, "{input:?} {edge:?} {domains:?} {readers:?}");
        }
    }
}
