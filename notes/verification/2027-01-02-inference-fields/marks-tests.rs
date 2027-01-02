
#[cfg(test)]
#[test]
fn default_endpoints_cannot_supply_an_unrelated_receiver() {
    let mut g = Graph::default();
    let (x, y, alias, leaf, shared) = (g.port(), g.port(), g.port(), g.port(), g.port());
    g.alternative(x, y);
    g.flow(alias, y);
    g.shared.values.insert((0, shared), shared);
    let normal = ReceiverCut::default();
    let local = ReceiverCut::default();
    assert!(g.receiver_support(&normal).is_none());
    let support = g.read_support(&normal, &local).unwrap();
    for id in [x, y, alias, shared] {
        assert!(!support.open(id));
    }
    assert!(support.open(leaf));
    assert!(normal.saved.get().is_none());
    let item = g.port();
    g.bind_list(x, item, true);
    assert!(g.read_support(&normal, &ReceiverCut::default()).is_none());
}

#[cfg(test)]
#[test]
fn an_earlier_decision_can_be_stuck_before_the_first_bound_arrives() {
    let mut g = Graph::default();
    let (s, r, t, shared) = (g.port(), g.port(), g.port(), g.port());
    let n = g.literal(Bound::scalar(Base::Int));
    let key = Field::Name("x".into());
    g.product(s, [(key.clone(), n)].into(), true);
    g.product(r, [(key, t)].into(), false);
    g.comparison(t, t, Comparison::Equality);
    g.shared.values.insert((0, shared), shared);
    let normal = ReceiverCut::default();
    let local = ReceiverCut::default();
    assert!(g.receiver_support(&normal).is_none());
    assert!(g.read_support(&normal, &local).unwrap().record(&g, s));
    let mut probe = g.decision_probe();
    assert_eq!(normal.solve(&mut probe, &mut g), None);
    g.flow(s, r);
    assert_eq!(g.solve(), Some(true));
    assert!(g.has_product(s));
}
