use super::*;

fn check(src: &str, walks: usize) {
    let (script, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    let mut expected = Vec::new();
    script
        .run_with_host(
            &mut expected,
            65536,
            crate::effect::nominal::syntax::script::Host::Preview,
        )
        .unwrap();
    let mut t = Report::default();
    let answer = execute::<false>(&p.0, 65536, &mut t, None).unwrap();
    assert_eq!(answer, expected, "{src}");
    assert_eq!(t.walks, walks, "{src}");
    for d in 0..=16 {
        assert_eq!(p.run(d), p.observe(d).map(|r| r.0), "depth {d} in {src}");
    }
}

const TREE: &str = r#"enum tree = leaf | node(tree, int, tree)
my walk t z f = case t:
    tree::leaf -> z
    tree::node(l, v, r) ->
        my a = walk l z f
        my b = f a v
        walk r b f
my tip k = tree::node(tree::leaf, k, tree::leaf)
my t = tree::node(tip 3, 7, tip 2)
"#;

#[test]
fn traversal_order_and_callback_environment_survive_nested_returns() {
    check(
        &format!("{TREE}my push z v = z*10+v\nsay: walk t 0 push"),
        1,
    );
    check(
        &format!("{TREE}my push n z v = z*n+v\nsay: walk t 0 (push 11)"),
        1,
    );
    check(
        &format!(
            "{TREE}my above k = walk t 1 (\\z v -> if v > k: z*10+v else: z)\nsay: above 2\nsay: above 6"
        ),
        2,
    );
}

#[test]
fn callbacks_can_close_over_other_callbacks_and_return_unit() {
    check(
        &format!(
            r#"{TREE}my apply g t =
    my push z v = z*10 + g v
    walk t 0 push
my add n v = n+v
say: apply (add 1) t
say: apply (add 2) t"#
        ),
        2,
    );
    check(
        &format!(
            r#"{TREE}my run t =
    my $seen = 0
    my note z v =
        &seen = $seen*10+v
        z
    my _ = walk t () note
    $seen
say: run t"#
        ),
        1,
    );
}

#[test]
fn strict_map_visit_forces_the_left_child_before_the_pair() {
    check(
        r#"use std::data::map::*
my less (x:str) (y:str) = x < y
my m = from_list less [("λ",5),("a",1),("ab",2),("日",3)]
say: m.fold 7 \h (k,v) -> std::int::mod (h*31+k.len*v) 1000003"#,
        1,
    );
}

#[test]
fn either_child_can_be_the_last_value_and_a_shared_child_runs_twice() {
    check(
        r#"enum expr = num int | var | add(expr,expr) | mul(expr,expr)
my eval x t = case t:
    expr::num v -> v
    expr::var -> x
    expr::add(l,r) -> eval x l + eval x r
    expr::mul(l,r) -> eval x l * eval x r
my a = expr::add(expr::num 3, expr::var)
my b = expr::mul(a,a)
say: eval 2 b
say: eval 5 b"#,
        2,
    );
}

#[test]
fn late_miss_restarts_without_exposing_the_private_prefix() {
    check(
        &format!("{TREE}my put z v = z*2000000000+v\nsay: walk t 1 put"),
        0,
    );
    for (rhs, fast) in [("z+v", 1), ("z*2000000000+v", 0)] {
        check(
            &format!(
                r#"{TREE}my run t =
    my $seen = 0
    my record z v =
        &seen = $seen*10+v
        {rhs}
    my sum = walk t 1 record
    $seen*100+sum
say: run t"#
            ),
            fast,
        );
    }
    check(
        &format!(
            r#"{TREE}act flip:
    our coin: () -> bool
my paths(action: [flip] _) = catch action:
    flip::coin(), k -> paths(k true) + paths(k false)
    v -> v
my choose z v =
    if v == 7:
        if flip::coin(): z*10+v else: z*10+9
    else: z*10+v
say: paths: walk t 0 choose"#
        ),
        0,
    );
}

#[test]
fn tail_descent_preserves_depth_and_replaces_all_arguments_together() {
    check(
        r#"enum chain = empty | link(int, chain)
my loop t a b = case t:
    chain::empty -> a*100+b
    chain::link(v,r) -> loop r b (a+v)
my xs = (0..<47).fold chain::empty \r i -> chain::link(i,r)
say: loop xs 1 2"#,
        1,
    );
}

#[test]
fn deeply_nested_owned_links_are_released_without_the_host_stack() {
    let tag = std::sync::Arc::new(Tag {
        comparison: None,
        named: Box::default(),
        error: None,
        name: "link".into(),
        grants: Box::default(),
    });
    let mut root = V::Unit;
    for n in 0..32_768 {
        root = V::tagged(tag.clone(), Some(V::tuple(vec![V::Small(n), root])));
    }
    let copy = root.clone();
    discard(root);
    assert_eq!(std::sync::Arc::strong_count(&tag), 32_769);
    discard(copy);
    assert_eq!(std::sync::Arc::strong_count(&tag), 1);
}

#[test]
fn terminal_cases_and_single_links_skip_specialization() {
    check(
        &format!(
            "{TREE}my push z v = z*10+v\nsay: walk tree::leaf 0 push\nsay: walk (tip 7) 0 push"
        ),
        0,
    );
}
