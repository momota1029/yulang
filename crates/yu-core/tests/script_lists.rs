#![cfg(feature = "syntax")]
//! Lists with data-dependent length in the ordinary script VM (§3.2,
//! §4.7, §5.2). Use the same entry for visible I/O, checks and roots.
use yu_core::effect::nominal::syntax::{
    Cause, Diagnostic, Prelude,
    script::{RunError, Script},
};

#[path = "script_lists/boxed_folds.rs"]
mod boxed_folds;
#[path = "script_lists/choice_folds.rs"]
mod choice_folds;
#[path = "script_lists/mixed_rows.rs"]
mod mixed_rows;
#[path = "script_lists/option_items.rs"]
mod option_items;
#[path = "script_lists/sequence_updates.rs"]
mod sequence_updates;
#[path = "script_lists/stored_rows.rs"]
mod stored_rows;

const FLIP: &str = r#"act flip:
    our coin: () -> bool
    our reject: () -> never
our all_paths(action: [flip] _) = catch action:
    flip::coin(), k -> all_paths(k true) + all_paths(k false)
    flip::reject(), _ -> []
    v -> [v]
"#;

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> (Vec<String>, String) {
    let script = compile(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let mut out = Vec::new();
    let roots = script
        .run(&mut out, 32)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"));
    (roots, String::from_utf8(out).unwrap())
}

fn search(src: &str) -> Vec<String> {
    run(&format!("{FLIP}{src}")).0
}

#[test]
fn indexing_stored_values_selects_one_environment_and_runs_the_key_once() {
    let src = r#"my add n = \m -> {say n; n + m}
my xs = [add 4, add 5, add 7]
my pick n = (xs[{say "key"; n}]) 1
(pick 2, pick 0, pick 1)"#;
    let (roots, out) = run(src);
    assert_eq!(roots, ["(8, 5, 6)"]);
    assert_eq!(out, "key\n7\nkey\n4\nkey\n5\n");
    let tags = "my xs = [:ready, :some 2]\n\
                my f i = case xs[i]: :ready -> 0, :some n -> n\n(f 0, f 1)";
    assert_eq!(run(tags).0, ["(0, 2)"]);
}

#[test]
fn indexing_a_stored_function_checks_bounds_before_calling() {
    for (items, len) in [("[f]", 1), ("[f, f]", 2)] {
        for index in [
            "-1".to_owned(),
            len.to_string(),
            "18446744073709551616".to_owned(),
        ] {
            let src = format!("my f x = {{say x; x}}\nmy fs = {items}\nsay: (fs[{index}]) 3");
            let mut out = Vec::new();
            let error = compile(&src).unwrap().run(&mut out, 100).unwrap_err();
            assert!(matches!(error, RunError::Abort(msg)
                if &*msg == format!("index {index} out of bounds for length {len}")));
            assert!(out.is_empty());
        }
    }
}

#[test]
fn all_paths_result_feeds_an_ordinary_loop() {
    let s = include_str!("../../../examples/playground/all-paths.yu");
    assert_eq!(run(s).1, "[11, 12, 21, 22]\n66\n");
}

#[test]
fn alternatives_preserve_order_multiplicity_and_visible_effects() {
    let (roots, out) = run(&format!(
        "{FLIP}all_paths {{say 1; my x=flip::coin(); say x; if x: flip::coin() else: false}}"
    ));
    assert_eq!(out, "1\ntrue\nfalse\n");
    assert_eq!(roots, ["[true, false, false]"]);
    assert_eq!(
        search("all_paths (if flip::coin(): 1 else: flip::reject())"),
        ["[1]"]
    );
    assert_eq!(
        search("all_paths (if flip::coin(): flip::reject() else: 1)"),
        ["[1]"]
    );
    assert_eq!(search("all_paths (flip::reject())"), ["[]"]);
    assert_eq!(
        search("all_paths (if flip::coin(): flip::reject() else: flip::reject())"),
        ["[]"]
    );
}

#[test]
fn different_lengths_and_element_tags_do_not_fix_a_runtime_shape() {
    assert_eq!(run("if true: [1] else: [2,3]").0, ["[1]"]);
    assert_eq!(run("if false: [1] else: [2,3]").0, ["[2, 3]"]);
    assert_eq!(
        search(r#"all_paths (if flip::coin(): "text" else: 2)"#),
        [r#"["text", 2]"#]
    );
    assert!(
        compile(&format!(
            r#"{FLIP}my xs=all_paths (if flip::coin(): 1 else: "text")
xs[0]+1"#
        ))
        .is_err()
    );
    assert!(
        compile(&format!(
            "{FLIP}my h (a:[flip] _) = catch a: flip::coin(), _ -> true, v -> [v]\nh (flip::coin())"
        ))
        .is_err()
    );
}

#[test]
fn lists_from_shots_can_be_reused_by_other_shots() {
    assert_eq!(
        search(
            "my xs=all_paths (if flip::coin(): 1 else: 2)
my rs=all_paths {my i=flip::coin(); if i: xs[1] else: xs[0]}
rs"
        ),
        ["[2, 1]"]
    );
    assert_eq!(
        search(
            "all_paths {my $xs=[0,0]; my i=if flip::coin(): 0 else: 1; &xs[i]=7; $xs[0]*10+$xs[1]}"
        ),
        ["[70, 7]"]
    );
}

#[test]
fn a_computed_empty_result_still_owns_one_center() {
    let uses = "my a:list bool=xs\nmy b:list int=xs\nb";
    assert_eq!(search(&format!("my xs=[]\n{uses}")), ["[]"]);
    for body in ["all_paths (flip::reject())", "{my f x=[]; f 0}"] {
        let src = format!("{FLIP}my xs={body}\n{uses}");
        assert!(compile(&src).is_err(), "{src}");
    }
    assert_eq!(
        search("my xs=all_paths (flip::reject())\nmy a:list bool=xs\na"),
        ["[]"]
    );
}

#[test]
fn list_demands_reach_earlier_reads_and_spreads_get_a_fresh_result_center() {
    assert_eq!(
        search(
            "my xs=all_paths (if flip::coin(): 1 else: 2)
xs[0]
my ys:list rat=xs
ys
xs[1]"
        ),
        ["1/1", "[1/1, 2/1]", "2/1"]
    );
    assert_eq!(
        search(
            "my xs=all_paths (if flip::coin(): 1 else: 2)
my ys=[..xs]
my a:list int=xs
my b:list rat=ys
xs
ys"
        ),
        ["[1, 2]", "[1/1, 2/1]"]
    );
    assert!(
        compile(&format!(
            "{FLIP}my xs=all_paths (if flip::coin(): 1 else: 2)\nmy b:list bool=xs\nb"
        ))
        .is_err()
    );
}

#[test]
fn a_range_or_list_spread_runs_each_operand_once_in_order() {
    assert_eq!(run("[0, ..(1..3), 4]").0, ["[0, 1, 2, 3, 4]"]);
    assert_eq!(run("my xs = [1, 2]\n[0, ..xs, 3]").0, ["[0, 1, 2, 3]"]);
    let (roots, out) = run("my f x = {say x; x}
[ f 0, ..(f(1)..f(3)), ..[f 4], f 5 ]");
    assert_eq!(roots, ["[0, 1, 2, 3, 4, 5]"]);
    assert_eq!(out, "0\n1\n3\n4\n5\n");
    assert_eq!(run("[0, ..(3..1), 5]").0, ["[0, 5]"]);
    let words = |n| compile(&format!("[..(1..{n})]")).unwrap().control_words();
    assert_eq!(words(1), words(10000000));
}

#[test]
fn spreading_a_selected_finite_range_uses_only_the_chosen_endpoints() {
    let (roots, out) = run("my f x = {say x; x}
pub collect(flag:bool): array int = [f 0, ..(if flag: (f(1)..f(2)) else: (f(3)..f(4))), f 9]
(collect true, collect false)");
    assert_eq!(roots, ["([0, 1, 2, 9], [0, 3, 4, 9])"]);
    assert_eq!(out, "0\n1\n2\n9\n0\n3\n4\n9\n");

    assert_eq!(
        run(
            "pub collect(flag:bool): array int = [0, ..(if flag: (1..<3) else: (4..<4)), 9]
(collect true, collect false)"
        )
        .0,
        ["([0, 1, 2, 9], [0, 9])"]
    );
}

#[test]
fn dynamic_any_patterns_slice_logical_elements_across_runs() {
    let src = r#"my p:list any=[..(1..3),(4,5),true]
case p: [x,..xs,y] -> (x,xs,y), _ -> (0,[],0)
my tail=case p: [_,..t] -> t, [] -> []
case tail: [_,..t,_] -> t, _ -> []
case p: [_,..xs,_] -> [..xs,..xs], _ -> []
case p: [_,..xs,_,_,_,_] -> xs, _ -> []
std::data::list::view_raw p"#;
    assert_eq!(
        run(src).0,
        [
            "(1, [2, 3, (4, 5)], true)",
            "[3, (4, 5)]",
            "[2, 3, (4, 5), 2, 3, (4, 5)]",
            "[]",
            "list_view::node [1, 2] [3, (4, 5), true]",
        ]
    );
}

#[test]
fn dynamic_any_patterns_guard_reads_and_keep_the_center() {
    let src = r#"our split(xs:list any)=case xs: [x,..rest,y] -> builtin::length rest, _ -> -1
my p:list any=if true: [] else: [(1,2),false]
split p
split [..(1..3),(1,2)]
case p: [x,..xs] -> x, [] -> 0"#;
    assert_eq!(run(src).0, ["-1", "2", "0"]);
    for bad in [
        "case p: [a,..] -> a+1, [] -> 0",
        "case p: [_,..xs] -> xs[2].0, _ -> 0",
        "my a:list int=[1]\ncase p: [_,..xs] -> xs, _ -> a",
    ] {
        assert!(
            compile(&format!("my p:list any=[..(1..3),(4,5),true]\n{bad}")).is_err(),
            "{bad}"
        );
    }
}

#[test]
fn dynamic_any_writes_keep_old_values_and_evaluate_each_operand_once() {
    let src = r#"my $p:list any=[..(1..3),(4,5),true]
my saved = $p
my tail=case $p: [_,..xs] -> xs, [] -> []
&p[{say "idx";3}]={say "value";[true,false]}
&p[0]=false
saved
tail
$p
$p[3]"#;
    let (roots, out) = run(src);
    assert_eq!(out, "idx\nvalue\n");
    assert_eq!(
        roots,
        [
            "()",
            "()",
            "[1, 2, 3, (4, 5), true]",
            "[2, 3, (4, 5), true]",
            "[false, 2, 3, [true, false], true]",
            "[true, false]"
        ]
    );
}

#[test]
fn dynamic_any_writes_change_length_and_move_elements_in_a_loop() {
    let src = r#"my $p:list any=[..(1..3),(4,5),true]
for i in 0..2: &p[i] = $p[i+1]
$p
&p=[]
$p
&p=[(1,2),3]
&p=[.. $p,6]
$p"#;
    assert_eq!(
        run(src).0,
        [
            "()",
            "[2, 3, (4, 5), (4, 5), true]",
            "()",
            "[]",
            "()",
            "()",
            "[(1, 2), 3, 6]"
        ]
    );
    let src = "our f(n:int,i:int)={my $p:list any=[..(1..n),(7,8)]; &p[i]=false; $p}
f 2 1
f 0 0";
    assert_eq!(run(src).0, ["[1, false, (7, 8)]", "[false]"]);
}

#[test]
fn dynamic_any_writes_check_the_logical_length() {
    for (items, len, index) in [
        ("[..(1..3),(4,5),true]", 5, "-1"),
        ("[..(1..3),(4,5),true]", 5, "5"),
        ("[..(1..3),(4,5),true]", 5, "18446744073709551616"),
        ("[]", 0, "0"),
    ] {
        let src = format!("my $p:list any={items}\n&p[{index}]=true");
        let err = compile(&src).unwrap().run(&mut Vec::new(), 32).unwrap_err();
        assert!(matches!(err, RunError::Abort(msg)
            if &*msg == format!("index {index} out of bounds for length {len}")));
    }
}

#[test]
fn dynamic_any_cells_keep_the_annotated_center_across_roots() {
    for bad in [
        "my $p:list any=[1,2]\n$p[0]+1",
        "my $p:list any=[(1,2)]\n$p[0].0",
        "my $p:list any=[1,2]\nmy q:list int = $p",
        "my $p:list any=[1,2]\n&p[0]+=1",
        "my $p:list any=[1,2]\n&p[true]=1",
        "my $p:list any=[1,2]\ncase $p: [x,..] -> x+1, _ -> 0",
        "my $p:list any=[1,2]\nmy q:list int=[3]\n&p=q",
        "my $p:list int=[1,2]\n&p[0]=false",
    ] {
        assert!(compile(bad).is_err(), "{bad}");
    }
}

#[test]
fn dynamic_any_writes_restore_local_cells_on_each_resumption() {
    let src = "all_paths {my $p:list any=[..(1..2),true];
        my i=if flip::coin():0 else:1; &p[i]=(i,3); say: $p; i}";
    let (roots, out) = run(&format!("{FLIP}{src}"));
    assert_eq!(roots, ["[0, 1]"]);
    assert_eq!(out, "[(0, 3), 2, true]\n[1, (1, 3), true]\n");
}

#[test]
fn dynamic_any_copy_keeps_its_center_and_owns_its_writes() {
    let init = "my $p:list any=[..(1..2),(4,5),true]\nmy $q = $p";
    let src = format!("{init}\n&q=[.. $q,false]\n&q[0]=true\n$p\n$q");
    assert_eq!(
        run(&src).0,
        [
            "()",
            "()",
            "[1, 2, (4, 5), true]",
            "[true, 2, (4, 5), true, false]"
        ]
    );
    assert!(compile(&format!("{init}\nmy a:list int=[1]\n&q=a")).is_err());
}

#[test]
fn dynamic_any_loops_revisit_the_updated_packets() {
    let src = "my $p:list any=[..(1..2),(4,5),true]
for i in 0..1: {say: $p; &p[i]=(i,2); &p[3]=i}
$p";
    let (roots, out) = run(src);
    assert_eq!(roots, ["()", "[(0, 2), (1, 2), (4, 5), 1]"]);
    assert_eq!(out, "[1, 2, (4, 5), true]\n[(0, 2), 2, (4, 5), 0]\n");
}

#[test]
fn dynamic_any_loops_check_whole_stores_and_match_each_new_length() {
    let src = "my $p:list any=[..(1..2),(4,5),true]
for i in 0..1: &p=[.. $p,i]
$p
for i in 0..2: &p = case $p: [_,..xs] -> xs, [] -> []
$p
for i in 0..4: &p = case $p: [_,..xs] -> xs, [] -> []
$p";
    assert_eq!(
        run(src).0,
        [
            "()",
            "[1, 2, (4, 5), true, 0, 1]",
            "()",
            "[true, 0, 1]",
            "()",
            "[]"
        ]
    );
    let bad = "my $p:list any=[1,2]\nmy a:list int=[1]\nfor i in 0..1: &p=a";
    assert!(compile(bad).is_err());
}

#[test]
fn dynamic_any_inferred_cells_use_the_source_type_even_for_homogeneous_values() {
    let src = r#"my p:list any=[1,2]
my $q=p
&q[0]=false
p
$q
our replace(xs:list any)={my $s=xs; &s[0]="ok"; $s}
replace [..(1..3)]"#;
    assert_eq!(
        run(src).0,
        ["()", "[1, 2]", "[false, 2]", r#"["ok", 2, 3]"#]
    );
    let init = "my p:list any=[1,2]\n";
    for bad in [
        "my $q=p\n$q[0]+1",
        "my alias=p\nmy $q=alias\n$q[1]+1",
        "my $q=p\nmy a:list int=[1]\n&q=a",
        "my $q:list int=p\n$q",
    ] {
        assert!(compile(&format!("{init}{bad}")).is_err(), "{bad}");
    }
}

#[test]
fn later_list_uses_choose_the_layout_before_a_write_through_an_alias() {
    let src = "my $xs = [7]
my &alias = &xs
my before = $xs
&alias[0] = (1,2)
my q:list any = $xs
(before,q)";
    assert_eq!(run(src).0, ["()", "([7], [(1, 2)])"]);
    let src = "our take (a:array any) = a
my $xs = []
&xs = [(1,2),false]
take $xs";
    assert_eq!(run(src).0, ["()", "[(1, 2), false]"]);
}

#[test]
fn an_inferred_dynamic_list_keeps_declared_siblings_through_a_call() {
    let src = "my id x = x
my $xs = id [{x:3,k:1}]
my v:list {x:any,k:float} = $xs
&xs[0] = {x:false,k:1.5}
(v,$xs)";
    assert_eq!(
        run(src).0,
        ["()", "([{k: 1.0, x: 3}], [{k: 1.5, x: false}])"]
    );
    let src = "my id x = x
my $xs = id []
my v:list (list any) = $xs
&xs = [[(1,2),false]]
(v,$xs)";
    assert_eq!(run(src).0, ["()", "([], [[(1, 2), false]])"]);
}

#[test]
fn dynamic_any_loop_reads_new_shapes_without_replaying_effects() {
    let src = r#"my $p:list any=[1,2]
for i in 0..1: {
    my before = $p
    &p[{say "index";i}]={say "value";(i,[i,i+1],(i,true))}
    say: before
}
case $p: [a,..t] -> (a,t), _ -> (0,[])"#;
    let (roots, out) = run(src);
    assert_eq!(
        out,
        "index\nvalue\n[1, 2]\nindex\nvalue\n[(0, [0, 1], (0, true)), 2]\n"
    );
    assert_eq!(
        roots,
        ["()", "((0, [0, 1], (0, true)), [(1, [1, 2], (1, true))])"]
    );
}

#[test]
fn dynamic_any_loop_preserves_nested_lengths_and_record_keys() {
    let src = "my $p:list any=[1,2,3]
for i in 0..1: {
    my q = $p
    &p[0]=[[i], [i,i+1]]
    &p[1]={x:[i],y:(true,i)}
    &p[2]=[(i,true),(i+1,false)]
    say: q
}
$p";
    let (roots, out) = run(src);
    assert_eq!(
        out,
        "[1, 2, 3]\n[[[0], [0, 1]], {x: [0], y: (true, 0)}, [(0, true), (1, false)]]\n"
    );
    assert_eq!(
        roots,
        [
            "()",
            "[[[1], [1, 2]], {x: [1], y: (true, 1)}, [(1, true), (2, false)]]"
        ]
    );
}

#[test]
fn dynamic_any_loop_does_not_unify_lists_that_share_a_packet_layout() {
    let src = r#"my $p:list any=[1,2]
my a:list int=[1,2]
my b:list str=["x"]
for i in 0..1: {my old = $p; &p[0]=a; &p[1]=b; say: old}
(a[0]+1,b[0]+"!")
$p"#;
    let (roots, out) = run(src);
    assert_eq!(roots, ["()", r#"(2, "x!")"#, r#"[[1, 2], ["x"]]"#]);
    assert_eq!(out, "[1, 2]\n[[1, 2], [x]]\n");
}

#[test]
fn dynamic_any_loop_specializes_each_call_separately() {
    let src = r#"our fill(x)={my $p:list any=[1,2]; for i in 0..1: {my q = $p; &p[i]=x; say: q}; $p}
fill [1,2]
fill (2,true,"x")"#;
    let (roots, out) = run(src);
    assert_eq!(
        roots,
        ["[[1, 2], [1, 2]]", r#"[(2, true, "x"), (2, true, "x")]"#]
    );
    assert_eq!(out, "[1, 2]\n[[1, 2], 2]\n[1, 2]\n[(2, true, x), 2]\n");
}

#[test]
fn dynamic_any_loop_keeps_errors_on_the_invalid_use_after_the_loop() {
    let prefix = "my $p:list any=[1,2]\nfor i in 0..1: {say: $p; &p[i]=(i,[i])}\n";
    for expr in ["$p[0].0", "$p[0]+1", "1+true"] {
        let src = format!("{prefix}{expr}");
        let err = compile(&src).err().expect("ill-typed use");
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        assert_eq!(&src[err.range], expr);
    }
}

#[test]
fn dynamic_any_loop_preserves_each_nested_heterogeneous_list() {
    let src = "my $p:list any=[0,1]
for i in 0..1: {
    my old = $p
    my x:list any=[..(1..i),(i,i+1)]
    &p[i]=[x,x]
    say: old
}
$p";
    let (roots, out) = run(src);
    assert_eq!(out, "[0, 1]\n[[[(0, 1)], [(0, 1)]], 1]\n");
    assert_eq!(
        roots,
        ["()", "[[[(0, 1)], [(0, 1)]], [[1, (1, 2)], [1, (1, 2)]]]"]
    );
}

#[test]
fn dynamic_any_loop_captures_the_inner_list_at_the_time_of_the_write() {
    let src = "my $p:list any=[1,2]
my $q:list any=[..(1..3),(4,5)]
for i in 0..1: {my a = $p; &p[i] = $q; &q[0]=i; say: a}
$p
$q";
    let (roots, out) = run(src);
    assert_eq!(out, "[1, 2]\n[[1, 2, 3, (4, 5)], 2]\n");
    assert_eq!(
        roots,
        [
            "()",
            "[[1, 2, 3, (4, 5)], [0, 2, 3, (4, 5)]]",
            "[1, 2, 3, (4, 5)]"
        ]
    );
}

#[test]
fn dynamic_any_loop_embeds_the_snapshot_before_the_write() {
    let src = r#"my $p:list any=["a",2]
for i in 0..2: {my old = $p; &p[0] = $p; say: old}
$p"#;
    let (roots, out) = run(src);
    assert_eq!(out, "[a, 2]\n[[a, 2], 2]\n[[[a, 2], 2], 2]\n");
    assert_eq!(roots, ["()", r#"[[[["a", 2], 2], 2], 2]"#]);

    let src = "my $p:list any=[1,2]\nfor i in 0..2: &p[0]=[$p[1]]\n$p";
    assert_eq!(run(src).0, ["()", "[[2], 2]"]);
}

#[test]
fn dynamic_any_loop_does_not_unroll_nested_pattern_results() {
    let src = "my $p:list any=[1,2]
for i in 0..1023: &p=[case $p: [x,..xs] -> [x], [] -> []]
$p";
    let expected = format!("{}1{}", "[".repeat(1025), "]".repeat(1025));
    assert_eq!(run(src).0, ["()", &expected]);
    for expr in ["$p[0][0]", "$p[0]+1", "$p[0].0"] {
        let bad = format!("{src}\n{expr}");
        let err = compile(&bad).err().expect("a nested packet is still any");
        assert_eq!(err.cause, Cause::InconsistentTypes);
        assert_eq!(&bad[err.range], expr);
    }
}

#[test]
fn dynamic_any_loop_copies_nested_items_to_an_independent_cell() {
    let src = "my $p:list any=[1,2]
my $q:list any=[false,3]
for i in 0..2: {say: $q; &p[0]=[$p[0],i]; &q[0]=$p[0]}
&p[0] = true
$p
$q";
    let (roots, out) = run(src);
    assert_eq!(out, "[false, 3]\n[[1, 0], 3]\n[[[1, 0], 1], 3]\n");
    assert_eq!(roots, ["()", "()", "[true, 2]", "[[[[1, 0], 1], 2], 3]"]);
}

#[test]
fn dynamic_any_loop_propagates_late_writes_through_cyclic_copies() {
    let src = "my $p:list any=[1,2]
my $q:list any=[false,3]
my $r:list any=[0]
for i in 0..3: {
    my old = $r
    &r[0]=$q[0]
    &q[0]=$p[0]
    &p[0]=[$q[0]]
}
$p
$q
$r";
    assert_eq!(
        run(src).0,
        ["()", "[[[[[1]]]], 2]", "[[[[1]]], 3]", "[[[1]]]"]
    );
}

#[test]
fn dynamic_any_loop_copies_a_pattern_tail_before_the_source_changes_shape() {
    let src = "my $p:list any=[1,2]
my $q:list any=[false,3]
for i in 0..2: {
    say: $q
    &q = (case $p: [_,..xs] -> xs, [] -> [])
    &p[1]=(i,true)
}
$p
$q";
    let (roots, out) = run(src);
    assert_eq!(out, "[false, 3]\n[2]\n[(0, true)]\n");
    assert_eq!(roots, ["()", "[1, (2, true)]", "[(1, true)]"]);
}

#[test]
fn list_fields_of_mutable_products_preserve_their_projected_rows() {
    let src = "my $p:{v:list (any,int),n:int}={v:[(7,1)],n:1,}
my saved = $p
my &alias = &p
for i in 0..2: &alias.v=[(($p.v[0].0,i),$p.v[0].1+1)]
saved
case $p: {v,n} -> (v[0],n+1)";
    assert_eq!(
        run(src).0,
        ["()", "{n: 1, v: [(7, 1)]}", "(((((7, 0), 1), 2), 4), 2)"]
    );

    let src = "my $p:{v:list (any,int),n:int}={v:[(7,1)],n:1,}
my $v = $p.v
&v[0]=((true,3),4)
$p
$v";
    assert_eq!(
        run(src).0,
        ["()", "{n: 1, v: [(7, 1)]}", "[((true, 3), 4)]"]
    );

    let prefix = "my $p:{v:list (any,int),n:int}={v:[(7,1)],n:1,}";
    for body in [
        "$p.v[0].0+1",
        "case $p: {v,n} -> v[0].0+1",
        "case $p.v: [(x,n),..] -> x+1, _ -> 0",
        "&p.v=[((1,true),false)]",
        "my xs:list (int,int)=[(1,2)]\n&p.v=xs",
        "my xs:list (int,int) = $p.v",
        "my xs:array (any,int) = $p.v",
    ] {
        let src = format!("{prefix}\n{body}");
        assert!(compile(&src).is_err(), "{src}");
    }
}

#[test]
fn fresh_product_literals_accept_context_at_each_call() {
    let src = "my f x = [(x,3)]
my $a:list (any,int) = f (1,true)
my b:list ((int,bool),int) = f (7,false)
&a[0]=(false,4)
$a
b[0].0.0+1";
    assert_eq!(run(src).0, ["()", "[(false, 4)]", "8"]);

    let src = "my f x = [(x,3)]
my a:list (any,int) = f (1,true)
case a: [(v,n)] -> (v,n+1), _ -> (0,0)";
    assert_eq!(run(src).0, ["((1, true), 4)"]);
    assert!(compile(&src.replace("(v,n+1)", "(v.0,n+1)")).is_err());

    let src = "my f x = [{v:x,n:3,}]
my ys:list {v:any,n:int} = f (1,true)
ys";
    assert_eq!(run(src).0, ["[{n: 3, v: (1, true)}]"]);

    for producer in [
        "my f ():list ((int,bool),int) = [((1,true),3)]",
        "my f ():array ((int,bool),int) = [((1,true),3)]",
        "my xs:list ((int,bool),int)=[((1,true),3)]\nmy f () = xs",
        "my f () = [((1,true),false)]",
    ] {
        let src = format!("{producer}\nmy ys:list (any,int)=f()\nys");
        assert!(compile(&src).is_err(), "{src}");
    }

    // Two uses of one call result still share its invariant center.
    let src = "my f x = [(x,3)]
my a = f (1,true)
my b:list ((int,bool),int) = a
my c:list (any,int) = a
c";
    assert!(compile(src).is_err());
}

#[test]
fn list_fields_check_fixed_siblings_across_calls() {
    let src = "my $p:{v:list (any,int),n:int}={v:[(7,1)],n:1,}
my f &r = &r.v=[((1,true),3),(false,4)]
f &p
$p";
    assert_eq!(
        run(src).0,
        ["()", "{n: 1, v: [((1, true), 3), (false, 4)]}"]
    );
    let bad = src.replace("(false,4)", "(false,true)");
    assert!(compile(&bad).is_err(), "{bad}");

    let read = "our read(p:{v:list (any,int),n:int})=p.v[0].1+p.n
read {v:[(7,1)],n:1,}";
    assert_eq!(run(read).0, ["2"]);
    assert!(compile(&read.replace(".1+p.n", ".0+p.n")).is_err());
}

#[test]
fn empty_list_fields_get_the_layout_of_their_declared_row_alias() {
    let src = "type row=(any,int)
type table={v:list row,n:int}
my $p:table={v:[],n:1,}
&p.v=[((1,true),2),(false,3)]
my $q = $p
&p.v=[]
$q
$p";
    assert_eq!(
        run(src).0,
        [
            "()",
            "()",
            "{n: 1, v: [((1, true), 2), (false, 3)]}",
            "{n: 1, v: []}"
        ]
    );

    let src = "type row={x:any,k:int}
my $p:{v:list row,n:int}={v:[],n:1,}
&p.v=[{x:(1,true),k:2,},{x:false,k:3,}]
case $p.v: [a,b] -> (a.x,b.k+1), _ -> (0,0)";
    assert_eq!(run(src).0, ["()", "((1, true), 4)"]);

    let src = "my $p:{v:list (int,int),n:int}={v:[],n:1,}
&p.v=[(2,3)]
$p.v[0].0+1";
    assert_eq!(run(src).0, ["()", "3"]);
}

#[test]
fn dynamic_any_product_cell_keeps_its_inferred_sibling_across_roots() {
    let src = "our pick(b:bool,xs:list any)=if b: [(xs[0],1),((1,true),2)] else: [(3,4)]
my $q=pick true [7]
my old = $q
&q[0]=((false,true),7)
old
case $q: [x,..t] -> (x.1+1,t), [] -> (0,[])
our next(xs:list (any,int),i:int)=xs[i].1+1
next $q 0
&q=[]
$q
&q=[(false,9)]
$q[0].1+1";
    assert_eq!(
        run(src).0,
        [
            "()",
            "[(7, 1), ((1, true), 2)]",
            "(8, [((1, true), 2)])",
            "8",
            "()",
            "[]",
            "()",
            "10"
        ]
    );

    for prefix in [
        "our pick(b:bool,xs:list any)=if b: [(xs[0],1),((1,true),2)] else: [(3,4)]
my $q=pick true [7]",
        "my $q:list (any,int)=[(1,2),((true,3),4)]",
    ] {
        for invalid in [
            "&q[0]=true",
            "&q[0]=(false,true)",
            "&q=[(true,false)]",
            "my $p = $q\n&p[0]=(false,true)",
            "&q[0]=(7,8)\n$q[0].0+1",
            "case $q: [x,..t] -> x.0+1, [] -> 0",
        ] {
            let src = format!("{prefix}\n{invalid}");
            let err = compile(&src).err().expect(&src);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
}

#[test]
fn a_reopened_list_field_still_requires_a_list_on_every_write() {
    for init in [
        "my ys:list {x:list any} = [{x:[7],}]\nmy $xs = ys",
        "my ys:list {x?:list any} = [{}]\nmy $xs = ys",
        "my $xs = [{}]\nmy v:list {x?:list any} = $xs",
    ] {
        for write in ["&xs[0] = {x:4,}", "&xs = [{x:4,}]"] {
            let src = format!("{init}\n{write}");
            assert_eq!(
                compile(&src).err().expect(&src).cause,
                Cause::InconsistentTypes,
                "{src}"
            );
        }
    }
}

#[test]
fn empty_inner_lists_keep_their_snapshot_when_the_first_record_arrives() {
    let src = "my $xs = [[]]
my v:list (list {x?:any}) = $xs
&xs = [[{}, {x:false,}]]
(v,$xs)";
    assert_eq!(run(src).0, ["()", "([[]], [[{}, {x: false}]])"]);
}

#[test]
fn optional_any_fields_survive_indexing_assignment_and_pattern_tails() {
    let src = r#"my $xs:list {x?:any}=[{}, {x:(1,2),}, {x:true,}]
my old = $xs
&xs[0]={x:"ok",}
&xs[1]={}
(old,$xs)
case $xs: [{x:a},..rest,{x:b}] -> (a,b,rest), _ -> (0,0,[])"#;
    assert_eq!(
        run(src).0,
        [
            "()",
            "()",
            r#"([{}, {x: (1, 2)}, {x: true}], [{x: "ok"}, {}, {x: true}])"#,
            r#"("ok", true, [{}])"#,
        ]
    );
    let src = "my xs:list {x?:any}=[{x:1,},{},{x:(3,4),}]
my $q = xs[1]
&q={x:48,}
$q
my $r = xs[0]
&r={}
$r
case xs: [{x:a},..rest,{x:b}] -> (a,b,rest), _ -> (0,0,[])";
    assert_eq!(
        run(src).0,
        ["()", "{x: 48}", "()", "{}", "(1, (3, 4), [{}])"]
    );
    assert_eq!(
        compile(
            "my xs:list {x?:any}=[{}, {x:1,}]
case xs[1]: {x=0}->x+1"
        )
        .err()
        .unwrap()
        .cause,
        Cause::Branch(yu_core::recursive::branch::Error::Inconsistent)
    );
    assert_eq!(
        compile(
            "my xs:list {x:any}=[{}, {x:1,}]
xs"
        )
        .err()
        .unwrap()
        .cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn optional_any_loops_copy_the_bit_and_only_expose_live_payloads() {
    let src = "my $r:list {k:int,x?:any}=[{k:1,}]
for i in 0..2: {
    my saved = $r[0]
    if i == 1: &r[0]={k:saved.k+1,} else: &r[0]={k:saved.k+1,x:(i,4)}
    say $r
}
$r";
    let (roots, out) = run(src);
    assert_eq!(out, "[{k: 2, x: (0, 4)}]\n[{k: 3}]\n[{k: 4, x: (2, 4)}]\n");
    assert_eq!(roots, ["()", "[{k: 4, x: (2, 4)}]"]);

    // A homogeneous initializer can start in ordinary scalar columns.
    let src = "my $xs:array {x?:any}=[{x:1,},{x:2,}]
for i in 0..1: &xs[i]={x:(i,i),}
$xs
case $xs[1]: {x=0} -> x";
    assert_eq!(run(src).0, ["()", "[{x: (0, 0)}, {x: (1, 1)}]", "(1, 1)"]);
}

#[test]
fn dynamic_any_loop_preserves_typed_siblings_of_dynamic_fields() {
    let src = "my $q:list (any,int)=[(1,2),(false,4)]
for i in 0..2: {
    my saved = $q
    &q[0]=((saved[0].0,i),saved[0].1+1)
    say: saved
}
$q
$q[0].1+1";
    let (roots, out) = run(src);
    assert_eq!(
        out,
        "[(1, 2), (false, 4)]\n[((1, 0), 3), (false, 4)]\n[(((1, 0), 1), 4), (false, 4)]\n"
    );
    assert_eq!(roots, ["()", "[((((1, 0), 1), 2), 5), (false, 4)]", "6"]);

    let src = "my $q:list {v:any,w:int}=[{w:1,v:7,},{v:(3,true),w:2,}]
for i in 0..1: {say: $q; &q[0]={w:$q[0].w+1,v:($q[0].v,i),}}
$q
$q[0].w+1";
    assert_eq!(
        run(src).0,
        ["()", "[{v: ((7, 0), 1), w: 3}, {v: (3, true), w: 2}]", "4"]
    );
}

#[test]
fn dynamic_any_cells_preserve_lists_in_sibling_fields() {
    let src = "my $p:list (any,list int)=[(7,[1]),((1,true),[2,3])]
for i in 0..1: {my saved = $p; &p[i]=((saved[i].0,i),saved[i].1+[4]); say: saved}
$p
$p[0].1[1]+$p[1].1[2]";
    let (roots, out) = run(src);
    assert_eq!(
        out,
        "[(7, [1]), ((1, true), [2, 3])]\n[((7, 0), [1, 4]), ((1, true), [2, 3])]\n"
    );
    assert_eq!(
        roots,
        ["()", "[((7, 0), [1, 4]), (((1, true), 1), [2, 3, 4])]", "8"]
    );

    let src = "my $p:list {v:any,xs:list int}=[{v:7,xs:[1],},{v:(1,true),xs:[2],}]
my $q = $p
&q[0]={xs:[3,4],v:true,}
$q[0].xs[1]+1
$p[0].xs[0]+1";
    assert_eq!(run(src).0, ["()", "5", "2"]);

    let src = "my $p:list (any,list (int,bool))=[(7,[]),((1,true),[(3,false)])]
for i in 0..1: &p[i]=([i],[(i+1,true)])
$p[0].1[0].0+$p[1].1[0].0";
    assert_eq!(run(src).0, ["()", "3"]);

    for write in [
        "&p[0]=(true,[false])",
        "&p[0]=(true,false)",
        "my $q = $p\n&q[0]=(false,[true])",
    ] {
        let src = format!("my $p:list (any,list int)=[(7,[1]),((1,true),[2,3])]\n{write}");
        assert_eq!(
            compile(&src).err().expect(&src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn dynamic_any_nested_product_lists_keep_fields_after_empty_writes() {
    let src = "my $p:list (list (any,int))=[[(7,1),((1,true),2)],[(2,3)]]
case $p: [[(x,n),..xs],..t] -> n+xs[0].1, _ -> 0
my old = $p
&p[0]=[]
case $p[0]: [x,..t] -> x.1+1, [] -> 0
$p
&p=[[],[(true,4)]]
$p[1][0].1+1
old[0][1].0";
    assert_eq!(
        run(src).0,
        ["3", "()", "0", "[[], [(2, 3)]]", "()", "5", "(1, true)"]
    );

    let prefix = "my $p:list (list (any,int))=[[(7,1),((1,true),2)],[(2,3)]]";
    for body in [
        "&p[0]=[(1,true)]",
        "&p[0]=[true]",
        "&p[0]=true",
        "my $q = $p\n&q[0]=[(1,true)]",
    ] {
        let src = format!("{prefix}\n{body}");
        assert_eq!(
            compile(&src).err().expect(&src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }

    // A bound alias is checked by the branch constraints.
    for body in [
        "my xs = $p[0]\nxs[0].0+1",
        "my a:list (int,int)=[(2,3)]\n&p[0]=a",
    ] {
        let src = format!("{prefix}\n{body}");
        assert_eq!(
            compile(&src).err().expect(&src).cause,
            Cause::Branch(yu_core::recursive::branch::Error::Inconsistent),
            "{src}"
        );
    }

    let empty = format!("{prefix}\n&p[0]=[]\n$p[0][0]");
    assert!(matches!(compile(&empty).unwrap().run(&mut Vec::new(),32),
        Err(RunError::Abort(msg)) if &*msg == "index 0 out of bounds for length 0"));
}

#[test]
fn dynamic_any_nested_product_lists_keep_independent_loop_snapshots() {
    let src = "my $p:list (list (any,int))=[[(7,1),((1,true),2)],[(2,3)]]
for i in 0..1: {my s = $p; &p[i]=[..s[0],(i,i)]; say: s}
$p[1][3].1+1
$p[0][1].0";
    let (roots, out) = run(src);
    assert_eq!(
        out,
        "[[(7, 1), ((1, true), 2)], [(2, 3)]]\n[[(7, 1), ((1, true), 2), (0, 0)], [(2, 3)]]\n"
    );
    assert_eq!(roots, ["()", "2", "(1, true)"]);

    let src = "my $q:list (list (list {v:any,n:int}))=[[[{n:1,v:7,},{v:(2,true),n:3,}]]]
for i in 0..1: {say: $q; &q[0]=[[{v:[i],n:i+1,}]]}
$q[0][0][0].n+1
$q[0][0][0].v";
    assert_eq!(run(src).0, ["()", "3", "[1]"]);
}

#[test]
fn a_captured_scalar_does_not_reveal_the_initializer_of_an_any_binding() {
    let src = "my $x:any=7\nmy $p:list any=[false]\n&p[0] = $x\n$p[0]";
    assert_eq!(run(src).0, ["()", "7"]);
    assert_eq!(
        compile("my $x:any=7\n$x+1").err().unwrap().cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn a_scalar_row_is_not_an_empty_column_in_a_mixed_literal() {
    for (items, expected) in [
        ("[(2,3),true]", "[(2, 3), true]"),
        ("[true,(2,3)]", "[true, (2, 3)]"),
        ("[{x:3,},true]", "[{x: 3}, true]"),
        ("[[2,3],true]", "[[2, 3], true]"),
    ] {
        let src = format!("my make()={items}\nmy xs:list any=make()\nxs");
        assert_eq!(run(&src).0, [expected]);
        let src = format!("my $p:list any=[7]\nmy put &r = &r={items}\nput &p\n$p");
        assert_eq!(run(&src).0, ["()", expected]);
        let bad = src.replace("list any", "list int");
        assert_eq!(
            compile(&bad).err().expect(&bad).cause,
            Cause::InconsistentTypes,
            "{bad}"
        );
    }
}

#[test]
fn list_patterns_cannot_project_a_tuple_from_a_scalar_alternative() {
    let prefix = "our f () = [((1,true),3),(false,4)]
my xs = f()
case xs: ";
    let valid = format!("{prefix}[(x,n),..] -> n+1, _ -> 0");
    assert_eq!(run(&valid).0, ["4"]);

    // A known first row must not erase the other row's bool lower bound.
    for arm in ["[(x,n),..] -> x.0", "[y,..] -> y.0.0"] {
        let src = format!("{prefix}{arm}, _ -> 0");
        let err = compile(&src).err().expect("mixed tuple projection");
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        assert_eq!(err.range.start, src.rfind(".0").unwrap(), "{src}");
        assert_eq!(&src[err.range], ".0");
    }
}

#[test]
fn a_mixed_element_keeps_its_common_tuple_fields_in_patterns() {
    let lib = Prelude::standard().unwrap();
    for (items, answer) in [
        ("[((1,true),3),(false,4)]", "4"),
        ("[(false,4),((1,true),3)]", "5"),
        ("[((1,true),3)]+[(false,4)]", "4"),
        ("[..[((1,true),3)],(false,4)]", "4"),
        ("[[((1,true),3)][0],(false,4)]", "4"),
    ] {
        let prefix = format!("our f()=\n    my xs={items}\n    case xs: ");
        let first = format!("{prefix}[(q,n),..] -> q, _ -> false\nf()");
        let (_, types) = lib.inspect_script(first.into()).unwrap();
        assert_eq!(
            types,
            [("f".into(), Some("() -> (bool | (int, bool))".into()))],
            "{items}"
        );
        let next = format!("{prefix}[(q,n),..] -> n+1, _ -> 0\nf()");
        assert_eq!(run(&next).0, [answer]);

        // Even an unused definition must check every possible row.
        for arm in ["[(q,n),..] -> q.0", "[row,..] -> row.0.0"] {
            let src = format!("{prefix}{arm}, _ -> 0\n0");
            let err = lib.compile_script(src.clone().into()).err().expect(&src);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
            assert_eq!(err.range.start, src.rfind(".0").unwrap(), "{src}");
            assert_eq!(&src[err.range], ".0");
        }
    }
}

#[test]
fn open_array_arms_share_tuple_bounds_without_fixing_the_fallback_arity() {
    let lib = Prelude::standard().unwrap();
    let item = "((int, int) | (int, int, int))";
    for arms in [
        "if b: [(1,2)] else: [(3,4,5)]",
        "case b: true -> [(1,2)], false -> [(3,4,5)]",
    ] {
        let start = format!("pub f(b:bool)=\n    my xs={arms}\n    ");
        for (body, ty, result) in [
            ("xs", format!("array {item}"), "([(1, 2)], [(3, 4, 5)])"),
            (
                "case xs: [h,..] -> h, _ -> (8,9)",
                item.into(),
                "((1, 2), (3, 4, 5))",
            ),
            ("if b: xs[0] else: (8,9)", item.into(), "((1, 2), (8, 9))"),
        ] {
            let src = format!("{start}{body}\n(f true,f false)");
            let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
            assert_eq!(
                types,
                [("f".into(), Some(format!("bool -> {ty}")))],
                "{src}"
            );
            assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), [result], "{src}");
        }
        for body in [
            "xs[0].0",
            r"xs.map (\row -> row.0)",
            "case xs: [(a,b),..] -> a, _ -> 0",
        ] {
            let src = format!("{start}{body}\n0");
            let err = lib.compile_script(src.clone().into()).err().expect(&src);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
}

#[test]
fn established_inner_lists_share_their_interval_in_new_outer_arrays() {
    let lib = Prelude::standard().unwrap();
    let start = "my id v=v\npub f(b:bool)(x:list (int,int))(y:list (int,int,int))=";
    for body in [
        "[x,y]",
        "[y]+[x]",
        "[just x,just y]",
        "[just x]+[just y]",
        "if b: [just x] else: [just y]",
        "case b: true -> [just y], false -> [just x]",
        "[id (just x),nil,just (id y)]",
        "[just (just x),just (just y)]",
        "[just (x,1),just (y,2)]",
        "[(x,(1,2)),(y,3)]",
        "[(y,(1,2)),(x,(3,4,5))]",
        "[((x,1),(1,2)),((y,2),3)]",
        "[just {a:x,},just {a:y,}]",
        "[[x][0],[y][0]]",
        "[(if b: just x else: nil),just y]",
        "[(if b: just (x,1) else: nil),just (y,2)]",
        "[just x,[just y][0]]",
        "[just x,nil]+[just y]",
        "\n    my n=1+2\n    [x,y]",
    ] {
        let src = format!("{start}{body}\n0");
        let err = lib.compile_script(src.clone().into()).err().expect(&src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
    for body in [
        "[x,y]",
        "[just x,just y]",
        "[just y]+[just x]",
        "[just (if true: x else: x),just y]",
        "[(if true: just x else: just x),just y]",
        "[x,[(3,4,5)]]",
    ] {
        let src = format!("my x:list (int,int)=[(1,2)]\nmy y:list (int,int,int)=[(3,4,5)]\n{body}");
        assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
    }
}

#[test]
fn established_inner_lists_keep_scalar_and_nested_constraints() {
    let lib = Prelude::standard().unwrap();
    for (a, b) in [
        ("int", "float"),
        ("int", "str"),
        ("any", "int"),
        ("(int,int)", "(int,str)"),
        ("(list int)", "(list float)"),
        ("(opt (int,int))", "(opt (int,int,int))"),
        ("{n:(int,int)}", "{n:(int,int,int)}"),
    ] {
        let src = format!("pub f(x:list {a})(y:list {b})=[just x,just y]\n0");
        let err = lib.compile_script(src.clone().into()).err().expect(&src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn established_inner_lists_remain_invariant_when_read_from_a_column() {
    let lib = Prelude::standard().unwrap();
    for (shape, row) in [
        ("(int,list T)", "(1,[V])"),
        ("{n:list T}", "{n:[V],}"),
        ("(opt (list T))", "just [V]"),
    ] {
        let bind = |name: &str, ty: &str, value: &str| {
            format!(
                "my {name}:list {}=[{}]\n",
                shape.replace('T', ty),
                row.replace('V', value)
            )
        };
        let start = bind("x", "(int,int)", "(1,2)") + &bind("y", "(int,int,int)", "(3,4,5)");
        for body in ["[..x,..y]", "[x[0],y[0]]"] {
            let src = format!("{start}{body}");
            assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
        }
    }
}

#[test]
fn established_inner_lists_still_allow_equal_items_and_fresh_element_copies() {
    let lib = Prelude::standard().unwrap();
    let start = "my x:list (int,int)=[(1,2)]\nmy y:list (int,int,int)=[(3,4,5)]\n";
    for (body, out) in [
        ("[x[0],y[0]]", "[(1, 2), (3, 4, 5)]"),
        ("[..x]+[..y]", "[(1, 2), (3, 4, 5)]"),
        (
            "[just x, nil, just x]",
            "[opt::just [(1, 2)], opt::nil, opt::just [(1, 2)]]",
        ),
        ("[just x]+[just []]", "[opt::just [(1, 2)], opt::just []]"),
    ] {
        let src = format!("{start}{body}");
        let script = lib.compile_script(src.clone().into()).unwrap();
        assert_eq!(script.run(&mut vec![], 128).unwrap(), [out], "{src}");
    }
}

#[test]
fn a_fixed_item_only_casts_a_fresh_construction_at_the_inner_boundary() {
    let lib = Prelude::standard().unwrap();
    for body in ["[just xs,just [2]]", "[just xs]+[just [2]]"] {
        let src = format!("my xs:list float=[1.5]\n{body}");
        let script = lib.compile_script(src.clone().into()).unwrap();
        assert_eq!(
            script.run(&mut vec![], 128).unwrap(),
            ["[opt::just [1.5], opt::just [2.0]]"],
            "{src}"
        );
    }
}

#[test]
fn spread_and_index_copy_array_inputs_at_a_branch_or_append() {
    let lib = Prelude::standard().unwrap();
    let start = "pub f(b:bool)=\n    my x:list (int,int)=[(1,2)]\n    my y:list (int,int,int)=[(3,4,5)]\n    ";
    // The original lists are pinned. Their elements can supply fresh
    // arrays with a common lower bound, without widening either input.
    for value in ["if b: [..[..x]] else: [..y]", "if b: [x[0]] else: [y[0]]"] {
        let src = format!(
            r"{start}my xs={value}
    xs.map (\v -> v)
(f true,f false)"
        );
        let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
        assert_eq!(
            types,
            [(
                "f".into(),
                Some("bool -> list ((int, int) | (int, int, int))".into())
            )],
            "{src}"
        );
        assert_eq!(
            script.run(&mut Vec::new(), 128).unwrap(),
            ["([(1, 2)], [(3, 4, 5)])"],
            "{src}"
        );
    }
    for body in [
        "if b: x else: y",
        "if b: x else: [..y]",
        "x+y",
        "case ([x[0]]+[y[0]]): [(a,b),..] -> a, _ -> 0",
        r"(if b: [..x] else: [..y]).map (\v -> v.0)",
    ] {
        let src = format!("{start}{body}\n0");
        let err = lib.compile_script(src.clone().into()).err().expect(&src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn writing_a_nested_tuple_alternative_keeps_the_other_rows_and_old_reads() {
    let lib = Prelude::standard().unwrap();
    for (left, right, slot, before, after) in [
        (
            "just (1,2)",
            "just (3,4,5)",
            "opt ((int, int) | (int, int, int))",
            "[opt::just (1, 2)]",
            "[opt::just (3, 4, 5)]",
        ),
        (
            "[(1,2)]",
            "[(3,4,5)]",
            "array ((int, int) | (int, int, int))",
            "[[(1, 2)]]",
            "[[(3, 4, 5)]]",
        ),
    ] {
        let src = format!(
            "pub f(b:bool)=
    my xs=if b: [{left}] else: [{right}]
    my $a=xs
    my old = $a
    &a[0]={right}
    (old,$a)
(f true,f false)"
        );
        let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
        let list = format!("list ({slot})");
        assert_eq!(
            types,
            [("f".into(), Some(format!("bool -> ({list}, {list})")))],
            "{src}"
        );
        assert_eq!(
            script.run(&mut Vec::new(), 128).unwrap(),
            [format!("(({before}, {after}), ({after}, {after}))")],
            "{src}"
        );
    }
}

#[test]
fn an_optional_row_keeps_both_arity_bounds_across_a_list_case() {
    let lib = Prelude::standard().unwrap();
    let start = "pub f(b:bool)=
    my xs=if b: [just (1,2)] else: [just (3,4,5)]
    ";
    let src = format!("{start}case xs: [v,..] -> v, _ -> just (0,0)\n(f true,f false)");
    let (script, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(
        types,
        [(
            "f".into(),
            Some("bool -> opt ((int, int) | (int, int, int))".into())
        )]
    );
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        ["(opt::just (1, 2), opt::just (3, 4, 5))"]
    );
    let src = r"pub f()=
    my xs=[just (1,2),just (3,4,5)]
    xs.map (\v -> case v: just t -> t.0, nil -> 0)
0";
    let err = lib.compile_script(src.into()).err().expect(src);
    assert_eq!(err.cause, Cause::InconsistentTypes);
    assert_eq!(&src[err.range], ".0");
}

#[test]
fn a_common_position_still_needs_one_arity_for_all_rows() {
    let start = "pub f()=\n    my xs=[(3,4,5)]+[(1,2)]\n    ";
    for select in ["xs[0].0", r"xs.map (\row -> row.0)"] {
        // An unused function must still report the selector itself.
        let src = format!("{start}{select}\n0");
        let err = compile(&src).err().expect(&src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        assert_eq!(&src[err.range], ".0");
        let shape = err.shape.unwrap();
        assert_eq!(shape.actual, "tuples with 2 and 3 positional fields");
        assert_eq!(shape.required, "a single tuple arity for field .0");
    }
    let pass = format!(
        r"{start}xs.map (\row -> row)
f()"
    );
    assert_eq!(run(&pass).0, ["[(3, 4, 5), (1, 2)]"]);
}

#[test]
fn declared_tuple_inputs_keep_their_arities_before_the_first_call() {
    let lib = Prelude::standard().unwrap();
    for (params, rows, call, ty) in [
        (
            "type pair = (int,int)\ntype triple = (int,int,int)\npub f(x:pair)(y:triple)",
            "[x,y]",
            "f (1,2) (3,4,5)",
            "(int, int) -> (int, int, int) -> array ((int, int) | (int, int, int))",
        ),
        (
            "pub f(x:list (int,int))(y:list (int,int,int))",
            "[..x]+[..y]",
            "f [(1,2)] [(3,4,5)]",
            "list (int, int) -> list (int, int, int) -> list ((int, int) | (int, int, int))",
        ),
        (
            "pub f(x:array (int,int))(y:array (int,int,int))",
            "[x[0],y[0]]",
            "f [(1,2)] [(3,4,5)]",
            "array (int, int) -> array (int, int, int) -> array ((int, int) | (int, int, int))",
        ),
    ] {
        let start = format!("{params}=\n    my xs={rows}\n    ");
        let src = format!("{start}xs\n{call}");
        let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
        assert_eq!(types, [("f".into(), Some(ty.into()))], "{src}");
        assert_eq!(
            script.run(&mut Vec::new(), 128).unwrap(),
            ["[(1, 2), (3, 4, 5)]"],
            "{src}"
        );
        for (expr, field) in [
            ("xs[0].0", ".0"),
            (r"xs.map (\v -> v.1)", ".1"),
            ("case xs: [v,..] -> v.0, _ -> 0", ".0"),
        ] {
            let src = format!("{start}{expr}\n0");
            let err = lib.compile_script(src.clone().into()).err().expect(&src);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
            assert_eq!(&src[err.range], field, "{src}");
        }
    }
}

#[test]
fn tuple_patterns_and_mapped_reads_check_every_forwarded_arity() {
    for (rows, select) in [
        (
            "[(3,4,5)]+[(1,2)]",
            r"case (xs.map (\v -> v)): [(x,y,z),..] -> x, _ -> 0",
        ),
        (
            "[(1,2)]+[(3,4,5)]",
            r"case (xs.fold [] (\r v -> r+[v])): [(x,y),..] -> x, _ -> 0",
        ),
        (
            "[(3,4,5)]+[(1,2)]",
            r"my $a=xs.fold [] (\r v->r+[v])
    &a[0]=(3,4,5)
    ($a).map (\row -> row.0)",
        ),
    ] {
        let src = format!("pub f()=\n    my xs={rows}\n    {select}\n0");
        assert_eq!(
            compile(&src).err().expect(&src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn binding_a_sibling_does_not_freeze_the_inner_tuple_of_an_open_list() {
    let src = "my p=[((1,true),3)]
my before=case p: [(x,y),..] -> y+1, _ -> 0
my xs=p+[(false,4)]
my after=case xs: [(x,y),..] -> y+1, _ -> 0
(before,after,xs)";
    assert_eq!(run(src).0, ["(4, 4, [((1, true), 3), (false, 4)])"]);
    let more = "my p=[((1,true),3)]
my xs=p+[((2,true,9),4)]
case xs: [(q,n),..] -> n+1, _ -> 0";
    assert_eq!(run(more).0, ["4"]);
}

#[test]
fn a_nested_tuple_demand_reaches_appended_rows_in_either_order() {
    let order = ["my k:list ((int,bool),int)=p", "my xs=p+[((2,true,9),4)]"];
    for [a, b] in [order, [order[1], order[0]]] {
        let src = format!("my p=[((1,true),3)]\n{a}\n{b}\nxs");
        assert_eq!(
            compile(&src).err().expect(&src).cause,
            Cause::Branch(yu_core::recursive::branch::Error::Inconsistent),
            "{src}"
        );
    }
}

#[test]
fn scalar_demands_check_all_alternatives_of_an_unused_tuple_binding() {
    let prefix = "pub f()=\n    my xs=[((1,true),3),(false,(4,5))]\n    ";
    let lib = Prelude::standard().unwrap();
    for body in ["case xs: [(q,n),..] -> n+1, _ -> 0", "xs[0].1+1"] {
        let src = format!("{prefix}{body}\n0");
        let err = lib.compile_script(src.clone().into()).err().expect(&src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
    let src = format!("{prefix}case xs: [(q,n),..] -> n, _ -> 0\nf()");
    assert_eq!(run(&src).0, ["3"]);
    let (_, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(
        types,
        [("f".into(), Some("() -> (int | (int, int))".into()))]
    );
}

#[test]
fn reopening_a_tuple_position_at_a_list_argument_checks_every_row() {
    let src = "our first xs=case xs: [(x,n),..] -> x.0, _ -> 0
my row=[((1,true),3)]
first [..row,(false,4)]";
    assert!(compile(src).is_err());
    let ok = src.replace("-> x.0", "-> n+1");
    assert_eq!(run(&ok).0, ["4"]);
}

#[test]
fn a_rebuilt_list_does_not_allocate_a_scalar_column_for_a_mixed_field() {
    let source = r#"my p=[((1,true),3),(false,4)]
my xs=p.fold [] (\out x -> out+[x])
case xs: [(x,n),..] -> n+1, _ -> 0"#;
    assert_eq!(run(source).0, ["4"]);
    assert!(compile(&source.replace("n+1", "x.0")).is_err());
}

#[test]
fn a_spread_keeps_the_producer_separate_from_the_new_item_center() {
    let source = "our f()=
    my p=[((1,true),3)]
    my xs=[..p,(false,4)]
    case xs: [(q,n),..] -> (p[0].0.0,n), _ -> (0,0)
f()";
    assert_eq!(run(source).0, ["(1, 3)"]);
    assert!(compile(&source.replace(".0.0,n", ".0.0,q.0")).is_err());
}

#[test]
fn open_elements_do_not_hide_other_literal_alternatives() {
    let lib = Prelude::standard().unwrap();
    for items in [
        "[(x,4),(true,5),((2,3),6)]",
        "[(true,5),(x,4),((2,3),6)]",
        "[((2,3),6),(true,5),(x,4)]",
    ] {
        let source = format!("our f x = {items}\nf 1");
        let (_, types) = lib.inspect_script(source.into()).unwrap();
        assert_eq!(
            types,
            [(
                "f".into(),
                Some("'a -> array ((('a | bool) | (int, int)), int)".into())
            )]
        );
    }
}

#[test]
fn finite_folds_keep_mixed_items_and_evaluate_callbacks_in_order() {
    let logged = r#"my f x = {say x; x}
[1,(2,true),false].map f"#;
    let (roots, output) = run(logged);
    assert_eq!(roots, ["[1, (2, true), false]"]);
    assert_eq!(output, "1\n(2, true)\nfalse\n");

    let reordered = r#"my xs = [1,(2,true),false]
xs.fold []: \a x -> [x]+a
xs.fold []: \a x -> a+[x,x]"#;
    assert_eq!(
        run(reordered).0,
        [
            "[false, (2, true), 1]",
            "[1, 1, (2, true), (2, true), false, false]"
        ]
    );

    let counted = r#"my $n = 0
my f x = {&n = $n+1; (x,$n)}
my xs = [(1,true),false,9].map f
(xs,$n,xs[1].1)"#;
    assert_eq!(
        run(counted).0,
        ["([((1, true), 1), (false, 2), (9, 3)], 3, 2)"]
    );
}

#[test]
fn mapping_a_mixed_row_preserves_its_common_projections_only() {
    let prefix = r#"my id x = x
our mk() = [((1,true),3),(false,4)].map id
my xs = mk()
"#;
    let read = format!("{prefix}my f i = xs[i].1+1\n(f 0,f 1)\ncase xs: [(q,n),..] -> n+1, _ -> 0");
    assert_eq!(run(&read).0, ["(4, 5)", "4"]);
    for bad in [
        "xs[0].0.0",
        "case xs: [(q,n),..] -> q.0, _ -> 0",
        "my ys:list ((int,bool),int) = xs\nys",
    ] {
        assert!(compile(&format!("{prefix}{bad}")).is_err(), "{bad}");
    }
}

#[test]
fn mixed_product_literals_preserve_common_fields_when_indexed() {
    for (rows, expected) in [
        ("[((1,true),3),(false,4)]", ["4", "5", "(1, true)", "false"]),
        ("[(false,4),((1,true),3)]", ["5", "4", "false", "(1, true)"]),
    ] {
        let src = format!(
            "our make () = {rows}
my xs = make()
my next i = xs[i].1+1
next 0
next 1
xs[0].0
xs[1].0"
        );
        let (script, types) = Prelude::standard()
            .unwrap()
            .inspect_script(src.into())
            .unwrap();
        assert_eq!(
            types,
            [(
                "make".into(),
                Some("() -> array ((bool | (int, bool)), int)".into())
            )]
        );
        assert_eq!(script.run(&mut vec![], 200).unwrap(), expected);

        for body in [
            "xs[0].0.0",
            "xs[1].0.0",
            "xs[0].1+false",
            "my ys:list ((int,bool),int) = xs",
        ] {
            let src = format!("my xs = {rows}\n{body}");
            assert!(compile(&src).is_err(), "{src}");
        }
    }

    let src = "my xs = [{v:(1,true),n:3,},{n:4,v:false,}]
xs[1].n+1
case xs[0]: {v,n} -> (v,n+1)";
    assert_eq!(run(src).0, ["5", "((1, true), 4)"]);
}

#[test]
fn a_scalar_or_a_mixed_list_cannot_satisfy_a_scalar_list_annotation() {
    for value in ["7", "[true,(1,2)]", "[(1,2),true]"] {
        let src = format!("my make()={value}\nmy xs:list int=make()\nxs");
        assert_eq!(
            compile(&src).err().expect(&src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn nested_sequence_fields_keep_the_element_annotation() {
    let src = "my p:{v:list (array (int,bool))}={v:[[(1,true)]],}\np.v";
    assert_eq!(run(src).0, ["[[(1, true)]]"]);
    assert!(compile(&src.replace("1,true", "true,1")).is_err());
    let src = "my $p:{v:list (list any)}={v:[[7]],}\nmy old = $p\n&p.v=[[false]]\n(old,$p)";
    assert_eq!(run(src).0, ["()", "({v: [[7]]}, {v: [[false]]})"]);
    assert!(compile(&src.replace(" any", " int")).is_err());
}

#[test]
fn nested_index_writes_check_each_step_and_the_live_lengths() {
    let init = "my $p:{v:list {x:list int,y:int}}={v:[{x:[7],y:1}],}";
    for write in [
        "&p.v[false].x[0]=4",
        "&p.v[0].x[false]=4",
        "&p.v[0].x[0]=true",
        "&p.v[0].z=4",
        "&p.v[0].y[0]=4",
    ] {
        let src = format!("our bad () = {{{init}; {write}}}");
        assert!(compile(&src).is_err(), "{src}");
    }
    for write in ["&p.v[2].y=4", "&p.v[0].x[2]=4"] {
        let src = format!("{init}\n{write}");
        let err = compile(&src).unwrap().run(&mut Vec::new(), 32).unwrap_err();
        assert!(
            matches!(err, RunError::Abort(msg) if msg.contains("index 2 out of bounds for length 1"))
        );
    }
}

#[test]
fn nested_fields_keep_their_declared_numeric_type() {
    let init = "my $p:{v:array (list {x:float,y:int})}={v:[[{x:3.0,y:4}]],}";
    for src in [
        format!("{init}\n&p.v[0][0].x=7\n$p.v[0][0].x"),
        format!("our f () = {{{init}; &p.v[0][0].x=7; $p.v[0][0].x}}\nf()"),
    ] {
        assert_eq!(run(&src).0.last().unwrap(), "7.0");
        assert!(compile(&src.replace("x=7", "x=true")).is_err(), "{src}");
    }
}

#[test]
fn nested_lists_keep_dynamic_and_fixed_elements_across_relayed_writes() {
    for kind in ["list", "array"] {
        let src = format!(
            "my $p:{{v:list ({kind} any),n:int}}={{v:[[7]],n:1,}}
my put &r x = &r.v[0][0]=x
my relay &r x = put &r x
my old = $p
relay &p (1,true)
(old.v,$p.v)"
        );
        assert_eq!(run(&src).0, ["()", "([[7]], [[(1, true)]])"]);
        assert!(compile(&src.replace(" any", " int")).is_err());
        let src = src
            .replace(" any", " (any,int)")
            .replace("[[7]]", "[[(7,1)]]")
            .replace("&p (1,true)", "&p ((1,true),2)");
        assert_eq!(run(&src).0, ["()", "([[(7, 1)]], [[((1, true), 2)]])"]);
        assert!(compile(&src.replace(",2)", ",false)")).is_err());
    }
}

#[test]
fn stored_record_views_project_after_evaluating_every_field_once() {
    let indexed = r#"my $xs:list {k:int} = [{k:1,x:{say "old";2}}, {k:2,}]
my before = $xs
&xs[1] = {x:{say "new";3},k:4}
(before,$xs)"#;
    let (roots, output) = run(indexed);
    assert_eq!(roots, ["()", "([{k: 1}, {k: 2}], [{k: 1}, {k: 4}])"]);
    assert_eq!(output, "old\nnew\n");

    let replaced = r#"my $xs:list {k:int} = [{k:1,x:2}, {k:2,}]
my before = $xs
&xs = [{k:4,x:{say "a";2}}, {y:{say "b";5},k:5}]
(before,$xs)"#;
    let (roots, output) = run(replaced);
    assert_eq!(roots, ["()", "([{k: 1}, {k: 2}], [{k: 4}, {k: 5}])"]);
    assert_eq!(output, "a\nb\n");

    let mapped = r#"my id x = x
my $xs = [{k:1,x:2}, {k:3,}].map id
my before:list {k:int} = $xs
&xs[0] = {k:4,y:5}
(before,$xs)"#;
    assert_eq!(
        run(mapped).0,
        ["()", "([{k: 1}, {k: 3}], [{k: 4}, {k: 3}])"]
    );
    for bad in [
        "my xs:list {k:int} = [{x:1,}]\nxs",
        "my $xs:array {k:int} = [{k:1,x:2}]\n&xs[0] = {k:false,x:2}",
        "my $xs:list {k:int} = [{k:1,}]\n&xs = [{k:2,},{x:3,}]",
    ] {
        assert!(compile(bad).is_err(), "{bad}");
    }
}

#[test]
fn a_branch_builds_presence_columns_only_for_its_own_rows() {
    for (choice, expected, effects) in [
        ("true", "([{}], [{x: 7}])", "gate\nleft\n"),
        ("false", "([{}], [{y: [4, 5]}, {y: []}])", "gate\n"),
    ] {
        for body in [
            r#"if ({say "gate";flag}): [{x:{say "left";7},}] else: [{y:[4,5],},{y:[],}]"#,
            r#"case ({say "gate";flag}): true -> [{x:{say "left";7},}], false -> [{y:[4,5],},{y:[],}]"#,
        ] {
            let src = format!(
                "my flag = {choice}\nmy $rows:list {{x?:int,y?:list int}} = [{{}}]\n\
                 my before = $rows\n&rows = {body}\n(before,$rows)"
            );
            let (roots, output) = run(&src);
            assert_eq!(roots, ["()", expected], "{src}");
            assert_eq!(output, effects, "{src}");
        }
    }
}

#[test]
fn a_patch_through_a_reference_uses_the_stored_record_view() {
    let src = r#"my set &p = &p[0].xs[0] = {x:{say "extra";4},k:3}
my $rows:list {xs:list {k:int}} = [{xs:[{k:1,}],}]
my before = $rows
set &rows
(before,$rows)"#;
    let (roots, output) = run(src);
    assert_eq!(roots, ["()", "([{xs: [{k: 1}]}], [{xs: [{k: 3}]}])"]);
    assert_eq!(output, "extra\n");
    // Without a declared view the new key is optional in the inner row.
    let (roots, output) = run(&src.replace(":list {xs:list {k:int}}", ""));
    assert_eq!(roots, ["()", "([{xs: [{k: 1}]}], [{xs: [{k: 3, x: 4}]}])"]);
    assert_eq!(output, "extra\n");
}

#[test]
fn indexed_writes_contribute_lower_bounds_to_open_elements() {
    let src = r#"my $xs=[1,2]
my before = $xs
my put &p i x = &p[i]=x
put &xs 1 false
my &ys = &xs
&ys[0]="k"
(before,$xs)"#;
    assert_eq!(run(src).0, ["()", "()", r#"([1, 2], ["k", false])"#]);

    let pairs = "my $pairs=[(1,2)]
for i in 0..<1: &pairs[i]=(true,3)
case $pairs: [(x,y)] -> (x,y+1), _ -> (1,0)";
    let rows = "my $xs=[{x:1,y:2}]
&xs[0]={x:true,y:3}
($xs[0].x,$xs[0].y+1)";
    for src in [pairs, rows] {
        assert_eq!(run(src).0, ["()", "(true, 4)"], "{src}");
    }

    for bad in [
        "my $xs=[1]\n&xs[0]=true\n$xs[0]+1",
        "my $xs=[1]\nmy ys:list int = $xs\n&xs[0]=true",
        "my $xs=[1]\n&xs[0]=true\nmy ys:list int = $xs",
        "my a:list int=[1]\nmy $xs=a\n&xs[0]=true",
        "my $xs=[{x:1,y:2}]\n&xs[0]={x:true,y:3}\n$xs[0].x+1",
    ] {
        assert!(compile(bad).is_err(), "{bad}");
    }
}

#[test]
fn inferred_numeric_cells_use_one_representation_across_writes() {
    let src = "my $xs=[1]
my before = $xs
&xs[0]=1.5
&xs[0]=2
(before,$xs)";
    assert_eq!(run(src).0, ["()", "()", "([1.0], [2.0])"]);
    let src = "my $xs=[]
&xs=[1]
for i in 0..<1: &xs[i]=1/2
&xs[0]=2
$xs";
    assert_eq!(run(src).0, ["()", "()", "()", "[2/1]"]);
}

#[test]
fn an_indexed_write_converts_only_the_incoming_numeric_element() {
    let src = "my $xs:list float=[1.5,2.5]
my before = $xs
my put &p i x = &p[i] = x
put &xs 0 3
put &xs 1 (1/2)
(before,$xs)";
    assert_eq!(run(src).0, ["()", "()", "([1.5, 2.5], [3.0, 0.5])"]);
    assert_eq!(
        run("my $xs:array rat=[1/2,3/2]\nmy &ys = &xs\n&ys[1]=7\n$xs").0,
        ["()", "[1/2, 7/1]"]
    );
    assert_eq!(
        run("my $xs:list float=[0.5,0.75]\n&xs[1]=9007199254740993\n$xs[1]").0,
        ["()", "9007199254740992.0"]
    );
    for (ty, x) in [
        ("list int", "1/2"),
        ("list rat", "2.0"),
        ("array float", "false"),
    ] {
        let src = format!("my $xs:{ty}=[1]\n&xs[0]={x}");
        assert!(compile(&src).is_err(), "{src}");
    }
    let err = compile("my $xs:list float=[1.0]\n&xs[1]=2")
        .unwrap()
        .run(&mut Vec::new(), 32)
        .unwrap_err();
    assert!(matches!(err, RunError::Abort(m) if m.contains("index 1 out of bounds for length 1")));
}

#[test]
fn indexed_writes_reopen_the_replacement_at_the_callers_element_type() {
    for (target, initial, expected) in [
        ("r[0]", "list any=[7]", "[[1, 2]]"),
        (
            "r[0].v[0]",
            "list {v:list any}=[{v:[7],}]",
            "[{v: [[1, 2]]}]",
        ),
    ] {
        let put = format!("my put &r = &{target}=[1,2]");
        let src = format!("{put}\nmy $p:{initial}\nput &p\n$p");
        assert_eq!(run(&src).0, ["()", expected], "{src}");
        let fixed = initial.replace(" any", " int");
        let src = format!("{put}\nour bad () = {{my $p:{fixed}; put &p}}");
        assert!(compile(&src).is_err(), "{src}");
    }
    for (initial, replacement) in [
        ("list (list int)=[[1]]", "[false]"),
        ("list (list int)=[[1]]", "(1,true)"),
        ("array (list any)=[[1]]", "(1,true)"),
    ] {
        let src =
            format!("my put &r = &r[0]={replacement}\nour bad () = {{my $p:{initial}; put &p}}");
        assert!(compile(&src).is_err(), "{src}");
    }
}

#[test]
fn indexed_record_fields_keep_the_write_and_the_fixed_siblings() {
    let init = "my $p:list {x:any,y:int}=[{x:1,y:7}]";
    for (writer, call) in [
        (
            "my put &r x = &r[0].x=x\nmy relay &r x = put &r x",
            "relay &p (1,true)",
        ),
        ("my put &r = &r[0].x=(1,true)", "put &p"),
    ] {
        let src = format!("{writer}\n{init}\n{call}\n$p");
        assert_eq!(run(&src).0, ["()", "[{x: (1, true), y: 7}]"], "{src}");
        for value in ["false", "(1,true)", "[1,2]"] {
            let src = format!("{writer}\nour bad () = {{{init}; {call}}}")
                .replace("[0].x", "[0].y")
                .replace("(1,true)", value);
            assert!(compile(&src).is_err(), "{src}");
        }
    }
}

#[test]
fn indexed_fields_check_the_key_and_item_even_in_unused_bodies() {
    let init = "my $p:{v:list (any,int),n:int}={v:[(7,1)],n:1,}";
    for write in [
        "&p.v[0]=((1,true),false)",
        "&p.v[0]=true",
        "&p.v[\"str\"]=(7,1)",
        "&p.w[0]=(7,1)",
        "&p.n[0]=1",
    ] {
        let src = format!("our bad () = {{{init}; {write}}}");
        assert!(compile(&src).is_err(), "{src}");
    }
    for write in ["&p.v[0]=false", "&p.v[0]+=true"] {
        let src = format!("our bad () = {{my $p:{{v:list int}}={{v:[3],}}; {write}}}");
        assert!(compile(&src).is_err(), "{src}");
    }
    let src = "my $p:{v:list int}={v:[1],}\n&p.v[1]=4";
    let err = compile(src).unwrap().run(&mut Vec::new(), 32).unwrap_err();
    assert!(
        matches!(err, RunError::Abort(msg) if msg.contains("index 1 out of bounds for length 1"))
    );
}

#[test]
fn indexed_product_writes_keep_dynamic_and_fixed_fields_across_calls() {
    for (init, target, read) in [
        ("my $p:list (any,int)=[(7,1)]", "r", "$p"),
        ("my $p:{v:list (any,int)}={v:[(7,1)],}", "r.v", "$p.v"),
        (
            "type row=(any,int)\nmy $p:{v:array row}={v:[(7,1)],}",
            "r.v",
            "$p.v",
        ),
    ] {
        let src = format!(
            "{init}\nmy put &r i = &{target}[i]=((1,true),2)\nmy f &s = put &s 0\nf &p\n{read}"
        );
        assert_eq!(run(&src).0, ["()", "[((1, true), 2)]"], "{src}");
        for bad in ["(false,true)", "((1,true),false)"] {
            let bad = src.replace("((1,true),2)", bad);
            assert!(compile(&bad).is_err(), "{bad}");
        }
    }
    let src = "my $p:{v:list (int,int)}={v:[(7,1)],}
my put &r = &r.v[0]=((1,true),2)
put &p";
    assert!(compile(src).is_err());
}

#[test]
fn indexed_writes_preserve_sibling_bounds_when_the_function_also_reads() {
    let init = "my $p:{u:list (int,int),v:list (any,int),n:int}={u:[(1,2)],v:[(7,1)],n:1,}";
    for (body, expected) in [
        ("{my t = $r.v[0].1; &r.v[0]=@; t}", "1"),
        ("{&r.v[0]=@; $r.v[0].1}", "2"),
        ("{&r.v[0]=@; case $r.v: [(a,b)] -> b, _ -> 0}", "2"),
        ("{my t = $r.u[0].1; &r.v[0]=@; t}", "2"),
        ("{my id x = x; &r.v[0]=id @}", "()"),
        ("&r.v[0]=if $r.n==1: @ else: (false,3)", "()"),
    ] {
        let src = format!("{init}\nmy put &r = {body}\nput &p\n$p.v");
        let good = src.replace('@', "((1,true),2)");
        assert_eq!(run(&good).0, [expected, "[((1, true), 2)]"], "{good}");
        for bad in ["(false,true)", "((1,true),false)"] {
            let bad = src.replace('@', bad);
            assert!(compile(&bad).is_err(), "{bad}");
        }
    }

    // Both arms must be checked even if the key and condition are constant.
    let src = format!("{init}\n&p.v[0]=if $p.n==0: ((1,true),2) else: (false,3)\n$p.v");
    assert_eq!(run(&src).0, ["()", "[(false, 3)]"]);
    assert!(compile(&src.replace("true),2", "true),false")).is_err());
}

#[test]
fn boxing_a_saved_branch_checks_the_fixed_slot_at_each_write() {
    for (first, second) in [("v", "w"), ("w", "v")] {
        let src = format!(
            "my $p:{{v:list (any,int),w:list (any,any),n:int}}={{v:[(1,2)],w:[(1,2)],n:0,}}
my x = if $p.n==1: ((1,true),3) else: (false,2)
&p.{first}[0]=x
&p.{second}[0]=x
$p.v"
        );
        assert_eq!(run(&src).0, ["()", "()", "[(false, 2)]"]);
        let bad = src.replace("true),3", "true),false");
        assert!(compile(&bad).is_err(), "{bad}");
    }
}

#[test]
fn indexed_writes_check_mixed_literals_after_resolving_the_receiver() {
    let src = "my $p:list (list any)=[[7]]
&p[0]=[(1,2),true]
$p[0][0]";
    assert_eq!(run(src).0, ["()", "(1, 2)"]);

    // Solving the literal in isolation used to lose the sibling check
    // when the initial scalar was followed by a product.
    for items in ["[true,(1,2)]", "[(1,2),true]"] {
        let src = format!(
            "my $p:list (list any,int)=[([7],1)]
&p[0]=({items},2)
$p[0].1+1"
        );
        assert_eq!(run(&src).0, ["()", "3"]);
        let bad = src.replace("],2)", "],true)");
        assert_eq!(
            compile(&bad).err().expect(&bad).cause,
            Cause::InconsistentTypes,
            "{bad}"
        );
    }

    // Resolving a string splice in the same body must not change
    // either the admissible list elements or their typed siblings.
    let src = r#"my $p:list (list any,int)=[([7],1)]
my $s = "abc"
for i in 0..0: {&s[0..<1] = "x"; &p[0]=([(1,2),true],1)}
$s
$p"#;
    assert_eq!(run(src).0, ["()", "\"xbc\"", "[([(1, 2), true], 1)]"]);
    let bad = src.replace("[(1,2),true],1", "[true,(1,2)],true");
    assert_eq!(
        compile(&bad).err().expect(&bad).cause,
        Cause::InconsistentTypes,
        "{bad}"
    );
}

#[test]
fn dynamic_any_list_fields_retain_their_own_lengths_and_element_constraints() {
    let src = "my $p:list (list any,int)=[([7,(1,true)],1),([2],2)]
case $p: [(a,n),..t] -> (builtin::length a)+n+t[0].1, [] -> 0
my saved = $p
&p[0]=([false,(2,true)],9)
$p[0].0[1]
$p[0].1+1
saved[0].0[0]
&p[1]=([],1)
$p";
    assert_eq!(
        run(src).0,
        [
            "5",
            "()",
            "(2, true)",
            "10",
            "7",
            "()",
            "[([false, (2, true)], 9), ([], 1)]"
        ]
    );

    // Even homogeneous initial values do not narrow the annotated
    // inner list. A separate location retains the same constraints.
    let prefix = "my $p:list (list any,int)=[([7],1),([2],2)]";
    for body in [
        "$p[0].0[0]+1",
        "&p[0]=(true,1)",
        "&p[0]=([1],true)",
        "my $q = $p\n&q[0]=([1],true)",
        "my a:list int=[3,4]\n&p[0]=(a,3)",
    ] {
        let src = format!("{prefix}\n{body}");
        assert_eq!(
            compile(&src).err().expect(&src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }

    let src = "my $p:list (list any,list any)=[([7,(1,true)],[3,4]),([2],[(2,true)])]
for i in 0..1: {say: $p; &p[0]=($p[0].1,$p[0].0)}
$p";
    let (roots, out) = run(src);
    assert_eq!(
        out,
        "[([7, (1, true)], [3, 4]), ([2], [(2, true)])]\n[([3, 4], [7, (1, true)]), ([2], [(2, true)])]\n"
    );
    assert_eq!(
        roots,
        ["()", "[([7, (1, true)], [3, 4]), ([2], [(2, true)])]"]
    );
}

#[test]
fn dynamic_any_loop_keeps_the_outer_shape_and_the_inner_length() {
    let src = "my $q:list (list any)=[[7],[(3,true)]]
for i in 0..1: {say: $q; &q[0]=[$q[0][0],(i,true)]}
$q";
    let (roots, out) = run(src);
    assert_eq!(out, "[[7], [(3, true)]]\n[[7, (0, true)], [(3, true)]]\n");
    assert_eq!(roots, ["()", "[[7, (1, true)], [(3, true)]]"]);

    let src = "my $q:list (any,int)=[]
&q=[(false,2),((true,3),4)]
for i in 0..1: {say: $q; &q[1]=$q[0]}
$q";
    assert_eq!(run(src).0, ["()", "()", "[(false, 2), (false, 2)]"]);
}

#[test]
fn dynamic_any_loop_copies_the_head_and_tail_of_a_pattern_as_record_fields() {
    let src = r#"my $p:list any=["start",2,3]
my $q:list any=[false,4]
for i in 0..2: {
    say: $q
    &q[0]=$p[0]
    &p[0]=(case $p: [x,..xs] -> {rest:xs,head:x}, [] -> {rest:[],head:i})
}
&p[1]=true
$q"#;
    let (roots, out) = run(src);
    assert_eq!(
        out,
        "[false, 4]\n[start, 4]\n[{head: \"start\", rest: [2, 3]}, 4]\n"
    );
    assert_eq!(
        roots,
        [
            "()",
            "()",
            r#"[{head: {head: "start", rest: [2, 3]}, rest: [2, 3]}, 4]"#
        ]
    );
}

#[test]
fn dynamic_any_loop_stages_all_siblings_before_reusing_a_tuple_recipe() {
    let src = r#"my $p:list any=["a",2]
for i in 0..1: {my old = $p; &p[0]=(($p[0],i),($p[1],i)); say: old}
$p"#;
    let (roots, out) = run(src);
    assert_eq!(out, "[a, 2]\n[((a, 0), (2, 0)), 2]\n");
    assert_eq!(roots, ["()", r#"[(((("a", 0), (2, 0)), 1), (2, 1)), 2]"#]);
}

#[test]
fn dynamic_any_loop_alternates_lists_and_tuples_without_exposing_any() {
    let prefix = "my $p:list any=[1,2]\nfor i in 0..2: &p[0]=(i,[$p[0]])\n";
    assert_eq!(
        run(&format!("{prefix}$p")).0,
        ["()", "[(2, [(1, [(0, [1])])]), 2]"]
    );
    for expr in ["$p[0].0", "$p[0][0]", "case $p: [x,..xs] -> x.0, [] -> 0"] {
        let bad = format!("{prefix}{expr}");
        let err = compile(&bad)
            .err()
            .expect("a product stored as any stays opaque");
        assert_eq!(err.cause, Cause::InconsistentTypes);
        assert_eq!(&bad[err.range], expr);
    }
}

#[test]
fn reference_update_preserves_alias_and_checks_both_index_bounds() {
    assert_eq!(
        search(
            "my xs=all_paths (if flip::coin(): 1 else: 2)
my $ys=xs
my $i=1
&ys[$i]=42
xs
$ys"
        ),
        ["()", "[1, 2]", "[1, 42]"]
    );
    for (expr, index) in [
        ("xs[-1]", -1),
        ("xs[2]", 2),
        ("&ys[-1]=42", -1),
        ("&ys[2]=42", 2),
    ] {
        let src = format!("{FLIP}my xs=all_paths (if flip::coin(): 1 else: 2)\nmy $ys=xs\n{expr}");
        assert!(
            matches!(compile(&src).unwrap().run(&mut Vec::new(),16),
            Err(RunError::Abort(s)) if s.as_ref()==format!("index {index} out of bounds for length 2")),
            "{src}"
        );
    }
}

#[test]
fn a_multi_shot_loop_revisits_the_correct_chunk_on_each_branch() {
    let roots = search(
        "all_paths {my $n=0; for i in [1, ..[2,3]]: &n=$n+(if flip::coin(): i else: 0); $n}",
    );
    assert_eq!(roots, ["[6, 3, 4, 1, 5, 2, 3, 0]"]);
}

#[test]
fn shortened_iteration_can_leave_before_the_other_shared_branches() {
    let mut src = String::from("my xs0=[10,20]\n");
    for i in 0..15 {
        src.push_str(&format!("my xs{}=xs{i}+xs{i}\n", i + 1));
    }
    src.push_str("xs15[65535]\nfor n in xs15: {say n; last}");
    let (roots, out) = run(&src);
    assert_eq!(roots, ["20", "()"]);
    assert_eq!(out, "10\n");
}

#[test]
fn unpacking_products_keeps_the_fields_of_each_shot_together() {
    let src = r#"my xs = {my a=each [1,2]; my b=each ["u","v"]; say a; (a,b)}.list
my (n,s) = xs[2]
say: (n+40,s+"!")
for (i,t) in xs: say: (i,t)
xs"#;
    let (roots, writes) = run(src);
    assert_eq!(
        writes,
        "1\n1\n2\n2\n(42, u!)\n(1, u)\n(1, v)\n(2, u)\n(2, v)\n"
    );
    assert_eq!(
        roots.last().unwrap(),
        r#"[(1, "u"), (1, "v"), (2, "u"), (2, "v")]"#
    );
    let bad = r#"my (x,y) = (each [(1,"a"),(2,"b")]).list[0]
y + 1"#;
    assert!(compile(bad).is_err());
}

#[test]
fn a_fixed_append_checks_structural_operands_before_the_function_is_called() {
    for bad in [
        "our add (x:list {x:int}) (y:list (int,int)) = x+y\n7",
        "our add (x:list (list int)) (y:list (int,int)) = x+y\n7",
        "our add (y:list (int,int)) = [(3,4,5)]+y\n7",
        "our add (x:list {x:(int,int)}) (y:list {x:list int}) = x+y\n7",
        "my x:list (list int) = [[3]]\nmy y:list (int,int) = [(1,2)]\nour add() = x+y\n7",
        "my join x y = x+y\nour add (x:list {x:int}) (y:list (int,int)) = join x y\n7",
        "our add (x:list (opt (int,int))) (y:list (opt (int,int,int))) = x+y\n7",
        "our add (x:list (opt (int,int))) = [just (3,4,5)]+x\n7",
        "my join x y=x+y\nour add (x:list (opt (int,int))) (y:list (opt (int,int,int)))=join x y\n7",
        "my want (x:list (opt (int,int)))=0\nour bad()=want ([just (1,2)]+[just (3,4,5)])\n7",
    ] {
        assert_eq!(
            compile(bad).err().expect(bad).cause,
            Cause::InconsistentTypes,
            "{bad}"
        );
    }

    let valid = "my join x y = x+y\nour add (x:array {a:int}) (y:list {a:int}) = join x y\nadd [{a:1,}] [{a:2,}]";
    assert_eq!(run(valid).0, ["[{a: 1}, {a: 2}]"]);
    let valid = "our add (x:list (opt (int,int))) = x+[just (3,4)]\nadd [nil,just (1,2)]";
    assert_eq!(
        run(valid).0,
        ["[opt::nil, opt::just (1, 2), opt::just (3, 4)]"]
    );
}

#[test]
fn appending_open_tuple_lists_keeps_every_bound_through_indexing() {
    let lib = Prelude::standard().unwrap();
    for (left, right, item, value) in [
        (
            "(1,2)",
            "(3,4,5)",
            "((int, int) | (int, int, int))",
            "[(1, 2), (3, 4, 5)]",
        ),
        (
            "((1,2),3)",
            "(4,(5,6))",
            "((int | (int, int)), (int | (int, int)))",
            "[((1, 2), 3), (4, (5, 6))]",
        ),
        ("(1,2)", "3", "(int | (int, int))", "[(1, 2), 3]"),
    ] {
        for src in [
            format!("pub xs = [{left}] + [{right}]"),
            format!("my a = [{left}]\nmy b = [{right}]\npub xs = a+b"),
            format!("my add x y = x+y\npub xs = add [{left}] [{right}]"),
        ] {
            let src = format!("{src}\nxs");
            let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
            assert_eq!(
                types,
                [("xs".into(), Some(format!("list {item}")))],
                "{src}"
            );
            assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), [value], "{src}");
        }
        let src = format!("pub pick i = ([{left}] + [] + [{right}])[i]\n[pick 0,pick 1]");
        let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
        assert_eq!(
            types,
            [("pick".into(), Some(format!("int -> {item}")))],
            "{src}"
        );
        assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), [value], "{src}");
    }
}

#[test]
fn appended_tuple_rows_keep_their_order_and_nested_owners() {
    let (roots, out) = run(r#"my xs=[{say "a"; (1,2)}]+[{say "b"; (3,4,5)}]
case xs: [x,y] -> (x,y), _ -> (1,0)"#);
    assert_eq!(out, "a\nb\n");
    assert_eq!(roots, ["((1, 2), (3, 4, 5))"]);

    for (expr, ty, values) in [
        (
            "[just (1,2)]+[just (3,4,5)]",
            "opt",
            "[opt::just (1, 2), opt::just (3, 4, 5)]",
        ),
        ("[[(1,2)]]+[[(3,4,5)]]", "array", "[[(1, 2)], [(3, 4, 5)]]"),
    ] {
        let src = format!("pub f()={expr}\nf()");
        let (script, types) = Prelude::standard()
            .unwrap()
            .inspect_script(src.into())
            .unwrap();
        assert_eq!(
            types,
            [(
                "f".into(),
                Some(format!("() -> list ({ty} ((int, int) | (int, int, int)))"))
            )]
        );
        assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), [values]);
    }
}

#[test]
fn an_annotated_alias_limits_the_common_element_in_either_order() {
    let lib = Prelude::standard().unwrap();
    let scalar = "my a=[(1,2)]\nmy b=[3]\nmy c=a+b\nmy fixed:list int=b\nc";
    assert!(lib.compile_script(scalar.into()).is_err());
    for (left, known, right) in [
        ("(1,2)", "(int,int)", "(3,4,5)"),
        ("((1,2),3)", "((int,int),int)", "(4,(5,6))"),
        ("(1,2)", "(int,int)", "3"),
    ] {
        let demand = format!("my fixed:list {known} = a");
        for expr in [format!("[{right}] + a"), format!("[] + a + [{right}]")] {
            let src = format!("my a = [{left}]\n{demand}\n{expr}");
            assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
        }
        let join = format!("pub xs = a + [{right}]");
        for statements in [format!("{demand}\n{join}"), format!("{join}\n{demand}")] {
            let src = format!("my a = [{left}]\n{statements}\nxs");
            assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
        }
    }
}

#[test]
fn tuple_columns_support_empty_alternatives_and_reusable_empty_literals() {
    let src = r#"my empty = []
my xs = if true: [(1,"a")] else: empty
my ys = if false: empty else: [(2,"b"),(3,"c")]
empty + xs + ys
empty + [4]
{my n=each 1..3; guard: n > 10; (n,n+1)}.list"#;
    assert_eq!(
        run(src).0,
        [r#"[(1, "a"), (2, "b"), (3, "c")]"#, "[4]", "[]"]
    );
    assert_eq!(run("[(1,2)] + [(1,2,3)]").0, ["[(1, 2), (1, 2, 3)]"]);
}

#[test]
fn empty_nominal_columns_use_the_declared_layout_and_preserve_the_owner() {
    let src = r#"struct entry { n:int, label:str }
struct group { entries:list entry }
my none = []
my g = group { entries:none, }
my xs: list entry = none
my ys = xs + g.entries + [entry { n:7,label:"ok" }]
say: builtin::length g.entries
say: (ys[0].n, ys[0].label)
say: none + [42]"#;
    for annotation in ["list entry", "list (entry)"] {
        assert_eq!(
            run(&src.replace("list entry", annotation)).1,
            "0\n(7, ok)\n[42]\n"
        );
    }
    let prefix = r#"struct entry { n:int }
struct other { n:int }
struct group { entries:list entry }
"#;
    for bad in [
        "group {entries:[1],}",
        "group {entries:[other {n:1,}],}",
        "my g = group {entries:[],}\ng.entries + [other {n:1,}]",
        "my g = group {entries:[entry {n:7,}],}\ng.entries + [other {n:1,}]",
    ] {
        assert!(
            matches!(
                compile(&format!("{prefix}{bad}")).err().unwrap().cause,
                yu_core::effect::nominal::syntax::Cause::InconsistentTypes
            ),
            "{bad}"
        );
    }
}

#[test]
fn updating_one_tuple_preserves_prior_snapshots_and_checks_the_row_index() {
    let src = r#"my xs = {my x=each 1..3; (x,x*x)}.list
my $ys = xs
&ys[1] = (40,2)
my (a,b) = $ys[1]
say: a+b
say xs
say $ys
&ys = []
say $ys"#;
    assert_eq!(
        run(src).1,
        "42\n[(1, 1), (2, 4), (3, 9)]\n[(1, 1), (40, 2), (3, 9)]\n[]\n"
    );
    for code in ["[(1,2)][1]", "my $xs = [(1,2)]\n&xs[1] = (3,4)"] {
        assert!(matches!(compile(code).unwrap().run(&mut Vec::new(),32),
            Err(RunError::Abort(msg)) if &*msg == "index 1 out of bounds for length 1"));
    }
}

#[test]
fn original_showcase_collects_tuples_before_display() {
    let code = compile(include_str!("../../../examples/showcase.yu")).unwrap();
    let mut bytes = Vec::new();
    code.run(&mut bytes, 65536).unwrap();
    assert_eq!(
        String::from_utf8(bytes).unwrap(),
        "25\n[(3, 4, 5), (5, 12, 13), (6, 8, 10), (9, 12, 15)]\nevery left dominated\n[[ok] hello, [err 404], ...]\n[111, 11, 101, 1, 110, 10, 100, 0]\n"
    );
}

#[test]
fn nested_columns_keep_shape_on_reads_writes_iteration_and_append() {
    let src = r#"my xs: list ((int, str), bool) = [((1, "a"), true), ((2, "b"), false)]
my replace ys =
    my $zs = ys
    &zs[0] = ((3, "c"), false)
    $zs
my walk ys = {
    my $count = 0
    for ((i, s), b) in ys:
        if b: &count = $count + i
    $count
}
(xs[1], walk xs, replace xs, xs + [], [] + xs)"#;
    assert_eq!(
        run(src).0,
        [
            r#"(((2, "b"), false), 1, [((3, "c"), false), ((2, "b"), false)], [((1, "a"), true), ((2, "b"), false)], [((1, "a"), true), ((2, "b"), false)])"#
        ]
    );
    assert_eq!(
        run("[((1,2),3)] + [(1,(2,3))]").0,
        ["[((1, 2), 3), (1, (2, 3))]"]
    );
    assert_eq!(
        run("if true: [((1,2),3)] else: [(1,(2,3))]").0,
        ["[((1, 2), 3)]"]
    );
    for bad in [
        "my xs: list ((int,int),int) = [(1,(2,3))]\nxs",
        "my $xs = [((1,2),3)]\n&xs[0] = (1,(2,3))\n$xs",
    ] {
        assert!(
            matches!(
                compile(bad).err().unwrap().cause,
                yu_core::effect::nominal::syntax::Cause::InconsistentTypes
            ),
            "{bad}"
        );
    }
}

#[test]
fn nested_tuple_collectors_retain_the_answer_shape_on_rejection() {
    let src = format!(
        "{FLIP}my event() = if flip::coin(): 1 else: flip::reject()\nall_paths ((event(),true), 42)"
    );
    assert_eq!(run(&src).0, ["[((1, true), 42)]"]);
}

#[test]
fn unit_rows_keep_cardinality_across_resumptions_and_checked_indexes() {
    let program = r#"use std::control::nondet::*
my ignore x = ()
(ignore (each [1,2,3,4])).list
(if nondet::branch(): () else: nondet::reject()).list"#;
    assert_eq!(run(program).0, ["[(), (), (), ()]", "[()]"]);
    assert_eq!(
        run("my xs: list () = [(),()]\nxs[1]\n[(1,()),(2,())]").0,
        ["()", "[(1, ()), (2, ())]"]
    );
    assert!(matches!(
        compile("[()][1]").unwrap().run(&mut Vec::new(), 32),
        Err(RunError::Abort(msg)) if &*msg == "index 1 out of bounds for length 1"
    ));
}

#[test]
fn scalar_list_annotations_ignore_transparent_type_groups() {
    let source = r#"pub keep (xs: list ((int))): list (int) = xs
my xs: list ((int)) = [42]
keep xs"#;
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(
        types,
        [("keep".into(), Some("list int -> list int".into()))]
    );
    assert_eq!(script.run(&mut vec![], 32).unwrap(), ["[42]"]);

    let wrong = source.replace("[42]", "[true]");
    assert!(matches!(
        compile(&wrong).err().unwrap().cause,
        yu_core::effect::nominal::syntax::Cause::InconsistentTypes
    ));
}

#[test]
fn scalar_list_groups_keep_empty_values_and_declared_effects() {
    let source = r#"pub f (): [out] list (int) = {say 1; [42]}
my empty: list ((int)) = []
empty
f()"#;
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(types, [("f".into(), Some("() -> [out] list int".into()))]);
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 32).unwrap(), ["[]", "[42]"]);
    assert_eq!(out, b"1\n");
}

#[test]
fn concatenated_columns_retain_empty_rows_and_check_each_leaf() {
    let src = r#"my rows: list (list (int, str)) = [[(1,"a")], [], [(2,"b"), (3,"c")], []]
rows[0]
rows[1]
rows[2]
rows[3]"#;
    assert_eq!(
        run(src).0,
        [r#"[(1, "a")]"#, "[]", r#"[(2, "b"), (3, "c")]"#, "[]"]
    );
    assert!(compile(&src.replace("(3,\"c\")", "(3,42)")).is_err());
}

#[test]
fn list_annotations_keep_tuple_commas_and_nested_lists() {
    let source = r#"my pair (xs: list ((int, str))) = xs
my singleton (xs: list (int,)) = xs
my nested (xs: list (list int)) = xs
pair [(42, "a")]
singleton [(42,)]
nested [[42]]"#;
    assert_eq!(run(source).0, [r#"[(42, "a")]"#, "[(42,)]", "[[42]]"]);
    assert!(compile(&source.replace("singleton [(42,)]", "singleton [42]")).is_err());
}

#[test]
fn grouped_open_list_annotations_keep_named_and_fresh_elements() {
    let source = r#"pub keep (x: list (('a))) = x
pub holes (x: list ((_))) (y: list (_)) = (x,y)
keep ["a"]
holes [42] ["b"]"#;
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("keep".into(), Some("list 'a -> list 'a".into())),
            (
                "holes".into(),
                Some("list 'a -> list 'b -> (list 'a, list 'b)".into())
            ),
        ]
    );
    assert_eq!(
        script.run(&mut vec![], 32).unwrap(),
        [r#"["a"]"#, r#"([42], ["b"])"#]
    );
    let (_, shared) = Prelude::standard()
        .unwrap()
        .inspect_script("pub f (x: list ('a)) (y: list (('a))) = x".into())
        .unwrap();
    assert_eq!(
        shared[0].1.as_deref(),
        Some("list 'a -> list 'a -> list 'a")
    );
    let wrong = "pub f (x: list ((_))) = x\nf 42";
    assert!(compile(wrong).is_err());
}

#[test]
fn the_qualified_standard_list_annotation_keeps_list_representation() {
    let lib = Prelude::standard().unwrap();
    for annotation in ["int", "((int))", "_", "'a"] {
        let short = format!("pub f (x: list {annotation}) = x\nf [1]");
        let qualified = short.replace("list ", "std::data::list::list ");
        let (_, short_types) = lib.inspect_script(short.into()).unwrap();
        let (script, types) = lib.inspect_script(qualified.into()).unwrap();
        assert_eq!(types, short_types);
        assert_eq!(script.run(&mut vec![], 32).unwrap(), ["[1]"]);
    }
    assert!(compile("pub f (x: std::data::list::list int) = x\nf [true]").is_err());
    let shadow = "mod std:
    pub mod data:
        pub mod list:
            pub struct list 'a { value: 'a }
pub f (x: std::data::list::list int) = x.value
f (std::data::list::list { value: 17 })";
    assert_eq!(run(shadow).0, ["17"]);
}

#[test]
fn the_qualified_standard_str_composes_with_scalar_lists_and_options() {
    let lib = Prelude::standard().unwrap();
    for (head, value, expected_type, root) in [
        ("list", "[\"a\"]", "list str -> list str", "[\"a\"]"),
        (
            "std::data::opt::opt",
            "opt::just \"a\"",
            "opt str -> opt str",
            "opt::just \"a\"",
        ),
    ] {
        let source = format!("pub f (x: {head} (std::text::str::str)) = x\nf ({value})");
        let (script, types) = lib.inspect_script(source.clone().into()).unwrap();
        assert_eq!(types, [("f".into(), Some(expected_type.into()))]);
        assert_eq!(script.run(&mut vec![], 32).unwrap(), [root]);
        let wrong = source.replace("\"a\"", "true");
        assert!(matches!(
            compile(&wrong).err().unwrap().cause,
            yu_core::effect::nominal::syntax::Cause::InconsistentTypes
        ));
    }
}

#[test]
fn qualified_nested_str_does_not_drop_an_effect_row() {
    let lib = Prelude::standard().unwrap();
    for name in ["str", "std::text::str::str"] {
        let source = format!("pub f (x: list ([out] {name})) = x\nf [\"a\"]");
        let error = lib.inspect_script(source.clone().into()).err().unwrap();
        assert_eq!(format!("{:?}", error.cause), "Unsupported(BracketRow)");
        assert_eq!(&source[error.range], "[out]");
    }
}
