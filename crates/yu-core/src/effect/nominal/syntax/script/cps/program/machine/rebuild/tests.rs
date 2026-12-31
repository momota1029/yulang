use super::*;

const TREE: &str = r#"enum tree = leaf | node(tree, int, tree)
my add(t: tree, k: int): tree = case t:
    tree::leaf -> tree::node(tree::leaf, k, tree::leaf)
    tree::node(l, v, r) -> if k < v: tree::node(add(l, k), v, r) else if v < k: tree::node(l, v, add(r, k)) else: t
my walk(t:tree,h:int):int = case t:
    tree::leaf -> h
    tree::node(l,v,r) -> walk(r, std::int::mod (walk(l,h)*31+v) 1000003)
"#;

fn check(src: &str, n: usize) {
    check_counts(src, Some(n), 0);
}

fn check_counts(src: &str, singles: Option<usize>, folds: usize) {
    let lib = Prelude::standard().unwrap();
    let (script, p) = lib.compile_cps_at(src.into(), None).unwrap();
    let mut expected = Vec::new();
    script
        .run_with_host(
            &mut expected,
            65536,
            crate::effect::nominal::syntax::script::Host::Preview,
        )
        .unwrap();
    let mut t = Report::default();
    let actual = execute::<false>(&p.0, 65536, &mut t, None).unwrap();
    assert_eq!(expected, actual);
    assert_eq!(t.tree_folds, folds, "{src}");
    if let Some(n) = singles {
        assert_eq!(t.rebuilt, n);
    }
    for d in [0, 1, 2, 3, 4, 7, 12, 27, 512] {
        assert_eq!(p.run(d), p.observe(d).map(|r| r.0), "{d}");
    }
}

#[test]
fn a_shared_path_survives_a_duplicate_and_both_directions() {
    check_counts(
        &format!(
            r#"{TREE}
my build n = (0..<n).fold tree::leaf: \t i -> add(t, std::int::mod (i*71) 97)
my a = build 173
my b = add(a,111)
my c = add(a,-1)
say: (walk(a,7),walk(b,7),walk(c,7),walk(add(a,55),7))"#
        ),
        Some(3),
        1,
    );
}

#[test]
fn an_effect_on_the_rebuilding_path_is_not_dropped() {
    let src = TREE.replace(
        "tree::node(add(l, k), v, r)",
        "{say k; tree::node(add(l,k),v,r)}",
    );
    check(
        &format!("{src}my a = add(tree::leaf,55)\nsay: walk(add(a,2),7)"),
        1,
    );
}

#[test]
fn a_tail_call_must_not_change_shared_ancestors_or_an_earlier_result() {
    check(
        &format!(
            r#"{TREE}
my twice t k = (add(t,k),add(t,0-k),t)
my step t k = add(t,k)
my a = add(tree::leaf,4)
my b = step a 9
my c = step b 1
my d = step c 7
my (l,r,t) = twice d 8
say: (walk(l,2),walk(r,3),walk(t,4),walk(d,4))
say: (walk(a,0),walk(b,0),walk(c,0),walk(d,0))"#
        ),
        6,
    );
}

#[test]
fn a_miss_on_one_child_leaves_the_other_child_available() {
    let src = TREE.replace(
        "tree::node(add(l, k), v, r)",
        "{say k; tree::node(add(l,k),v,r)}",
    );
    check(
        &format!(
            "{src}my a = add(tree::leaf,55)\nsay: walk(add(a,77),7)\nsay: walk(add(a,2),7)\nsay: walk(add(a,88),7)"
        ),
        3,
    );
}

#[test]
#[cfg(not(target_family = "wasm"))]
fn the_path_plan_is_derived_again_after_loading() {
    use crate::effect::nominal::syntax::script::cps::Program as Executable;
    let src = format!("{TREE}my a = add(tree::leaf,55)\nsay: walk(add(a,2),7)");
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let mut cold = Vec::new();
    p.encode(&mut cold).unwrap();
    let cached = |p: &Executable| {
        p.0.functions
            .iter()
            .any(|f| matches!(f.rebuild.get(), Some(Some(_))))
    };
    assert!(!cached(&p));
    let expected = p.observe(65536).unwrap().0;
    assert_eq!(p.run(65536).unwrap(), expected);
    assert!(cached(&p));
    let mut warm = Vec::new();
    p.encode(&mut warm).unwrap();
    assert_eq!(cold, warm);
    let restored = Executable::decode(&warm).unwrap();
    assert!(!cached(&restored));
    assert_eq!(restored.run(65536).unwrap(), expected);
    assert!(cached(&restored));
}

#[test]
fn direct_reducer_reuses_a_shared_seed_in_both_directions() {
    check_counts(
        &format!(
            r#"{TREE}
my seed = [7,3,1,11,2].fold tree::leaf add
my left = [1,2,0,3,4,5].fold seed add
my right = [13,9,8,12,8,7].fold seed add
say: (walk(seed,7),walk(left,7),walk(right,7))"#
        ),
        Some(0),
        3,
    );
}

#[test]
fn a_computed_key_can_precede_the_tree_argument() {
    let src = TREE
        .replace("add(t: tree, k: int)", "add(k: int, t: tree)")
        .replace("add(l, k)", "add(k, l)")
        .replace("add(r, k)", "add(k, r)");
    check_counts(
        &format!(
            r#"{src}
my build (m:int) = [(7,5),(1,3),(8,4),(2,1),(2,0)].fold tree::leaf \t (i,j) -> add(i*m+j,t)
say: (walk(build 2,7),walk(build 17,7))"#
        ),
        Some(0),
        2,
    );
}

#[test]
fn late_effect_or_overflow_replays_the_original_fold() {
    let src = TREE.replace(
        "tree::node(add(l, k), v, r)",
        "{say k; tree::node(add(l,k),v,r)}",
    );
    check_counts(
        &format!(
            r#"{src}
my seed = add(tree::leaf,4)
my result = [6,7,8,9,1,0].fold seed add
say: (walk(seed,7),walk(result,7))"#
        ),
        None,
        0,
    );
    check_counts(
        &format!(
            r#"{TREE}
my result = [3,2,1,4,2000000000].fold tree::leaf \t i -> add(t, i*i*i)
say: walk(result,7)"#
        ),
        None,
        0,
    );
}

#[test]
fn text_keys_keep_the_first_value_on_a_tie() {
    let src = TREE.split("my walk").next().unwrap().replace("int", "str");
    check_counts(
        &format!(
            r#"{src}
say: ["z","あ","a","λ","z","b"].fold tree::leaf add"#
        ),
        Some(0),
        1,
    );
}
