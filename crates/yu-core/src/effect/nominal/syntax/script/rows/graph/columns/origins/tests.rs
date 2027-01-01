use super::*;
use crate::effect::nominal::syntax::Prelude;

thread_local! {
    pub(super) static EXPANSIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn lambda(lib: &Prelude) -> Node {
    lib.parse(r"(\x -> 1)".into())
        .unwrap()
        .descendants()
        .find(|n| n.kind() == K::LambdaExpression)
        .unwrap()
}

#[test]
fn fixed_unary_replies_skip_growing_environments() {
    let lib = Prelude::standard().unwrap();
    let driver = lib.script_driver(|_| false).unwrap();
    let site = lambda(lib);
    let mut g = Graph::default();
    let mut env = LexicalPorts::new();
    for i in 0..256 {
        env.insert(format!("v{i}"), g.port());
        let item = g.port();
        let row = g.row();
        let out = g.port();
        let int = Bound::scalar(Base::Int);
        match i % 3 {
            0 => g.supply(out, int),
            1 => g.require(out, int),
            _ => {
                let input = g.literal(int);
                g.before.push(out, input);
            }
        }
        env.insert("x", item);
        g.column_lambda(&site, 0, &[(item, row)], out, env.clone());
    }
    EXPANSIONS.set(0);
    g.resolve_column_plans(&driver);
    assert_eq!(g.column_plans.len(), 256);
    assert!(
        g.column_plans
            .iter()
            .all(|(_, plan)| matches!(plan, ColumnPlan::Fixed(RowShape::Leaf)))
    );
    assert_eq!(EXPANSIONS.get(), 0);
}

#[test]
fn a_first_demand_keeps_item_binding_and_visitor_priority() {
    let mut g = Graph::default();
    let item = g.port();
    let shared = g.port();
    let other = g.port();
    let out = g.port();
    g.before.extend(out, [other, shared]);
    g.before.push(shared, out);
    let env = LexicalPorts::from([("z", shared), ("a", shared), ("b", other), ("c", item)]);
    let edges = OnceCell::new();
    let scope = Scope {
        edges: &edges,
        item: Some(item),
        bindings: Some(&env),
    };
    for mapper in [false, true] {
        EXPANSIONS.set(0);
        let origins = scope.defer(mapper.then(|| scope.expand(&g)));
        // The visitor uses a stack. The last incoming port is visited
        // first, and the earliest binding of that port supplies its name.
        for _ in 0..2 {
            assert!(
                matches!(origins.observe(&g, out, true).2, Some(Origin::Binding(name)) if name == "a")
            );
            assert!(matches!(
                origins.observe(&g, item, true).2,
                Some(Origin::Item)
            ));
        }
        assert_eq!(EXPANSIONS.get(), 1);
    }
}

#[test]
fn a_scalar_alternative_does_not_hide_a_forwarded_structured_item() {
    let lib = Prelude::standard().unwrap();
    let driver = lib.script_driver(|_| false).unwrap();
    let site = lambda(lib);
    let mut g = Graph::default();
    let item = g.literal(Bound::scalar(Base::Int));
    let product = g.port();
    let other = g.port();
    g.product(product, [(Field::Index(0), other)].into(), true);
    g.product_bounds.entry(item).or_default().push(product);
    let reply = g.port();
    g.before.push(reply, item);
    let edges = OnceCell::new();
    let scope = Scope {
        edges: &edges,
        item: Some(item),
        bindings: None,
    };
    let mut layout = Layout::applied(&driver, &site);
    layout.inputs = scope.defer(None);
    layout.item = true;
    layout.target = Target::Reply;
    assert!(matches!(
        layout.plan(&g, reply, 0),
        Some(ColumnPlan::Source(Origin::Item))
    ));
    assert!(layout.uses_item);
}
