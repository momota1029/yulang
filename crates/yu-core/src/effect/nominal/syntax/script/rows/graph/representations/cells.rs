use super::*;

fn node() -> Node {
    let text: Arc<str> = "1".into();
    let header = Arc::new(yu_syntax::scan_header(text.clone()));
    Node::new_root(
        yu_syntax::parse_file(text, header, Arc::default())
            .green()
            .clone(),
    )
}

#[test]
fn a_collapsed_cell_still_checks_the_original_input() {
    let site = node();
    let mut g = Graph::default();
    let f = g.literal(Bound::scalar(Base::Float));
    let i = g.port();
    g.before.push(i, f);
    g.column_cell(&site, i, f, &Default::default());
    g.prepare_dispatch(false);
    assert!(g.float_cells[&site]);

    g.collapse_cycles();
    assert_eq!(g.value_root(i), f);
    assert!(g.before[i].is_empty());
    g.prepare_dispatch(false);
    assert!(!g.float_cells[&site]);
    g.reference_centers.clear();
    g.column_cell(&site, f, f, &Default::default());
    g.prepare_dispatch(false);
    assert!(!g.float_cells[&site]);
}

#[test]
fn cyclic_cell_needs_a_float_hit_and_an_actual_producer_without_exclusions() {
    let site = node();
    let mut g = Graph::default();
    let cap = g.literal(Bound::scalar(Base::Float));
    g.assumed.alternatives.resize(cap + 1, None);
    g.assumed.alternatives[cap] = Some(Bound::scalar(Base::Int));
    let i = g.port();
    let j = g.port();
    g.before.push(i, j);
    g.before.push(j, i);
    g.before.push(j, cap);
    g.column_cell(&site, i, cap, &Default::default());
    g.expression_site(i, &site);
    let _cache = g.prepare_dispatch(true).unwrap();
    assert!(g.float_cells.is_empty());

    let read = |g: &mut Graph| {
        g.prepare_dispatch(false);
        g.float_cells.remove(&site).unwrap()
    };
    assert!(!read(&mut g));
    let real = g.literal(Bound::scalar(Base::Float));
    g.before.push(i, real);
    assert!(read(&mut g));
    let incompatible = g.literal(Bound::scalar(Base::Bool));
    g.before.push(j, incompatible);
    assert!(!read(&mut g));
}

#[test]
fn a_float_key_alone_cannot_specialize_a_cell() {
    let site = node();
    let mut g = Graph::default();
    let i = g.literal(Bound::scalar(Base::Int));
    let float = Bound::scalar(Base::Float);
    g.literal(float); // An unrelated real producer bypasses the graph-wide shortcut.
    g.assumed.alternatives.resize(i + 1, None);
    g.assumed.alternatives[i] = Some(float);
    assert_eq!(Table::seed(&g, i).key(), Some(Base::Float));
    g.column_cell(&site, i, i, &Default::default());
    g.prepare_dispatch(false);
    assert!(!g.float_cells[&site]);
}
