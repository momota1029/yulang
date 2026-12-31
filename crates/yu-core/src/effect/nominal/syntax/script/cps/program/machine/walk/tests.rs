use super::*;
#[cfg(all(feature = "jit", target_pointer_width = "64"))]
mod compiled;

fn check(src: &str, walks: usize) -> Report {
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
    t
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

pub(super) fn link_tag() -> Arc<Tag> {
    Arc::new(Tag {
        comparison: None,
        named: Box::default(),
        error: None,
        name: "link".into(),
        grants: Box::default(),
    })
}

#[test]
fn deeply_nested_owned_links_are_released_without_the_host_stack() {
    let tag = link_tag();
    let mut root = V::Unit;
    for n in 0..32_768 {
        root = match n % 3 {
            0 => V::Variant(
                Rc::new((tag.clone(), Some(V::tuple(vec![V::Small(n), root])))),
                false,
            ),
            1 => V::tagged_fields(tag.clone(), smallvec::smallvec![V::Small(n), root]),
            _ => V::tagged_fields(
                tag.clone(),
                smallvec::smallvec![V::Small(n), V::Unit, V::Unit, V::Unit, V::Unit, root],
            ),
        };
    }
    let copy = root.clone();
    discard(root);
    assert_eq!(std::sync::Arc::strong_count(&tag), 32_769);
    discard(copy);
    assert_eq!(std::sync::Arc::strong_count(&tag), 1);
}

#[test]
fn the_inline_tuple_is_visible_only_through_the_payload() {
    for width in 2..=6 {
        let node = V::tagged_fields(link_tag(), (0..width).map(V::Small).collect());
        assert!(matches!(
            (&node, width),
            (V::Node(_), 2..=3) | (V::WideNode(_), 4..=6)
        ));
        let owner = Handle::Value(&node);
        assert!(owner.fields().is_none());
        let (_, Some(payload)) = owner.variant().unwrap() else {
            panic!()
        };
        assert!(payload.variant().is_none());
        let fields = payload.fields().unwrap();
        assert_eq!(fields.len(), width as usize);
        assert!(matches!(fields.last(), Some(V::Small(x)) if *x == width - 1));
    }
}

const MIXED: &str = r#"enum chain = empty | link(int, chain) | wide(int, int, int, int, int, chain)
my walk t z f = case t:
    chain::empty -> z
    chain::link(v,r) -> walk r (f z v) f
    chain::wide(a,b,c,d,e,r) -> walk r (f z (a+b+c+d+e)) f
my push z v = z*10+v
my tail = chain::link(3,chain::empty)
my run k = walk (chain::wide(k,2,3,4,5,tail)) 0 push
say: run 1
say: run 9"#;

#[test]
fn traversal_can_mix_both_compact_widths() {
    check(MIXED, 2);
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

const REQUEST: &str = r#"act out:
    our give: int -> int
my step z v = z + out::give v
"#;

#[test]
fn reuse_rechecks_callbacks_environments_and_partial_arguments() {
    let report = check(
        &format!(
            r#"{TREE}my plus i z v = z+i*v
my minus i z v = z-i*v
my run t i =
    my f = if i > 2: minus i else: plus i
    walk t i f
say: (0..<6).fold 0: \s i -> s + run t i"#
        ),
        6,
    );
    assert_eq!(report.walk_hits, 4);
    let report = check(
        &format!(
            r#"{TREE}my run t i =
    my $seen = i
    my read n = $seen+n
    my add z v =
        &seen = $seen+v
        z + read v
    my a = walk t 0 add
    a+$seen
say: run t 3 + run t 11"#
        ),
        2,
    );
    assert_eq!(report.walk_hits, 1);
}

#[test]
fn handler_installations_have_distinct_seeds_and_tables() {
    let report = check(
        &format!(
            r#"{TREE}{REQUEST}my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
my other(x: [out] _, s: int) = catch x:
    out::give v, k -> other(k (v+s), s-2)
    ans -> ans+s
my run t i =
    if std::int::mod i 2 == 0: total(walk t i step, i)
    else: other(walk t i step, i)
say: (0..<6).fold 0: \s i -> s + run t i"#
        ),
        6,
    );
    assert_eq!((report.walk_hits, report.walk_sends), (4, 18));
}

#[test]
fn cut_discards_parent_returns_and_publishes_only_the_prefix() {
    let report = check(
        &format!(
            r#"{TREE}{REQUEST}my first(x: [out] _, s: int) = catch x:
    out::give v, k -> if v == 7: v+s else: first(k v, s+1)
    ans -> ans+s
my run t =
    my $seen = 0
    my add z v =
        &seen = $seen*10+v
        z + out::give v
    my a = first(walk t 0 add, 0)
    a*10000+$seen
say: run t"#
        ),
        1,
    );
    assert_eq!((report.walk_sends, report.walk_cuts), (1, 1));
    let report = check(
        &format!(
            r#"{TREE}{REQUEST}my first(x: [out] _, s: int) = catch x:
    out::give v, _ -> v+s
    ans -> ans+s
say: first(walk t 0 step, 9)"#
        ),
        1,
    );
    assert_eq!(report.walk_cuts, 1);
}

#[test]
fn overflows_in_the_owner_and_the_producer_restore_both_states() {
    check(
        &format!(
            r#"{TREE}{REQUEST}my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
my run t =
    my $seen = 0
    my add z v =
        &seen = $seen*10+v
        z*2000000000 + out::give v
    my a = total(walk t 1 add, 0)
    a*10000+$seen
say: run t
say: total(walk t 0 step, 9223372036854775806)"#
        ),
        0,
    );
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn serialized_programs_start_cold_and_recheck_depth() {
    use crate::effect::nominal::syntax::script::cps::Program as Executable;
    let src = format!(
        r#"{TREE}{REQUEST}my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
say: total(walk t 0 step, 5)"#
    );
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let mut cold = Vec::new();
    p.encode(&mut cold).unwrap();
    let run = |p: &Executable, hits| {
        let mut r = Report::default();
        assert_eq!(
            execute::<false>(&p.0, 65536, &mut r, None).unwrap(),
            b"38\n"
        );
        assert_eq!((r.walks, r.walk_hits, r.walk_sends), (1, hits, 3));
    };
    run(&p, 0);
    let mut warm = Vec::new();
    p.encode(&mut warm).unwrap();
    assert_eq!(cold, warm);
    let restored = Executable::decode(&warm).unwrap();
    run(&restored, 0);
    for depth in 0..=12 {
        assert_eq!(restored.run(depth), restored.observe(depth).map(|r| r.0));
    }
    run(&p, 1);
    run(&restored, 1);
}

const FLOAT_REPLY: &str = r#"my real (v:float) = v
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
my run root =
    my $seen = 0
    my visit z v =
        &seen = $seen*10+v
        z + real (out::give v)
    my a = total(walk root 0.5 visit, 0)
    a+$seen
"#;

#[test]
fn a_checked_float_parameter_after_a_reply_preserves_state() {
    let src = format!("{TREE}{REQUEST}{FLOAT_REPLY}say: run t\nsay: run t");
    let r = check(&src, 2);
    assert_eq!(r.walk_sends, 6);
}

#[test]
fn only_committed_scalar_float_conversions_are_fixed() {
    let mut p = Program::default();
    p.conversions.push(Shape::Number(Base::Float));
    p.conversions.push(Shape::Number(Base::Rat));
    p.conversions
        .push(Shape::List(std::sync::Arc::new(Shape::Number(Base::Float))));
    let x = Src::Local(1);
    assert!(p.requires_float(Instr::Cast(2, x, 0)));
    for i in [1, 2] {
        assert!(!p.requires_float(Instr::Cast(2, x, i)));
    }
    for comparison in [false, true] {
        for (src, fixed) in [
            (Src::Minimum(Base::Float), true),
            (Src::Minimum(Base::Rat), false),
            (Src::Local(3), false),
            (Src::Up(0), false),
        ] {
            assert_eq!(p.requires_float(Instr::Widen(2, x, src, comparison)), fixed);
        }
    }
}
