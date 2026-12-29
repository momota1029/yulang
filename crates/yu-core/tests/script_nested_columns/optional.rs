//! A missing value consumes no payload. A present empty list consumes one.
use super::*;

fn output(src: &str) -> String {
    let mut out = Vec::new();
    compile(src).run(&mut out, 64).unwrap();
    String::from_utf8(out).unwrap()
}

#[test]
fn an_option_in_a_product_keeps_its_constructor_and_payload_annotation() {
    let src = "my row:{k:opt int,ys:list (opt int)}={k:nil,ys:[nil,just 4]}
(row.k,row.ys[1])";
    assert_eq!(run(src), ["(opt::nil, opt::just 4)"]);

    let src = "my f(x:{k:opt (list int)})=case x.k: just xs -> xs[0], nil -> 0
(f {k:just [4],},f {k:nil,})";
    assert_eq!(run(src), ["(4, 0)"]);

    let src = "my f(x:{k?:opt int})=case x: {k=just 4} -> k
(f {},f {k:nil,},f {k:just 7,})";
    assert_eq!(run(src), ["(opt::just 4, opt::nil, opt::just 7)"]);
}

#[test]
fn unused_products_still_check_option_payloads() {
    use yu_core::effect::nominal::syntax::Cause;
    let lib = Prelude::standard().unwrap();
    for (ty, value) in [
        ("opt int", "just true"),
        ("opt int", "4"),
        ("list (opt int)", "[just true]"),
    ] {
        let src = format!("my wrong()=\n    my row:{{k:{ty}}}={{k:{value},}}\n    1\n0");
        let issue = lib.compile_script(src.clone().into()).err().expect(&src);
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{src}: {issue:?}");
    }
}

#[test]
fn inferred_cell_rows_keep_keys_added_and_removed_by_indexed_writes() {
    let direct = "my $a = [{x:1,y:[2]}]\n&a[0] = {x:4,z:[5]}";
    assert_eq!(run(&format!("{direct}\n$a")), ["()", "[{x: 4, z: [5]}]"]);

    let lib = Prelude::standard().unwrap();
    let src = r#"pub rows flag =
    my $a = [{x:1,y:[2]}]
    if flag: &a[0] = {x:4,z:[5]}
    $a
my get row = case row: {z:v} -> v[0], _ -> 0
my before = rows false
my after = rows true
my {y:missing=[9]} = after[0]
(before, after, before.map get, after.map get, missing[0])"#;
    let (script, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(
        types,
        [(
            "rows".into(),
            Some("bool -> list {x: int, y?: array int, z?: array int}".into())
        )]
    );
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        ["([{x: 1, y: [2]}], [{x: 4, z: [5]}], [0], [5], 9)"]
    );
    for use_site in ["$a[0].y", "$a[0].z", "my t:list {x:int,y:list int} = $a"] {
        let src = format!("{direct}\n{use_site}");
        assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
    }
}

#[test]
fn inferred_presence_tracks_nested_rows_aliased_writes_and_empty_fields() {
    let src = r#"my put &s r = &s[0] = r
my $a=[{x:1,z:[]},{x:2,v:[3,4]}]
my old = $a
put &a {v:[5,6],new:7}
(old,$a)"#;
    assert_eq!(
        run(src),
        [
            "()",
            "([{x: 1, z: []}, {v: [3, 4], x: 2}], [{new: 7, v: [5, 6]}, {v: [3, 4], x: 2}])"
        ]
    );
    assert_eq!(
        run("my $a=[{key:0,v:[nil]}]\nmy old = $a\n&a[0]={other:7,}\n(old,$a)"),
        ["()", "([{key: 0, v: [opt::nil]}], [{other: 7}])"]
    );
    for write in [
        "&a[0] = ({y:2,},8)",
        "&a = [({y:2,},8)]",
        "for i in 0..1: &a[i-i] = ({y:2,},8)",
    ] {
        let src = format!("my $a=[({{x:1,}},7)]\nmy old = $a\n{write}\n(old,$a)");
        assert_eq!(run(&src), ["()", "([({x: 1}, 7)], [({y: 2}, 8)])"], "{src}");
    }
}

#[test]
fn option_payloads_infer_presence_only_for_open_record_fields() {
    let src = r#"pub rows flag =
    my $xs = [just {a:1,}]
    if flag: &xs[0] = just {b:2,}
    $xs
(rows false,rows true)"#;
    let lib = Prelude::standard().unwrap();
    let (script, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(
        types,
        [(
            "rows".into(),
            Some("bool -> list (opt {a?: int, b?: int})".into())
        )]
    );
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        ["([opt::just {a: 1}], [opt::just {b: 2}])"]
    );
    let fixed = src.replace("my $xs =", "my $xs:list (opt {a:int}) =");
    assert!(lib.compile_script(fixed.into()).is_err());
}

#[test]
fn inferred_optional_columns_specialize_each_invocation() {
    let src = r#"pub swap x y =
    my $xs = [{a:x,}]
    my old = $xs
    &xs[0] = {b:y,}
    (old,$xs)
swap (1,2) [3]
swap {x:4,} 5"#;
    let lib = Prelude::standard().unwrap();
    let (script, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(
        types,
        [(
            "swap".into(),
            Some("'a -> 'b -> (list {a?: 'a, b?: 'b}, list {a?: 'a, b?: 'b})".into())
        )]
    );
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        ["([{a: (1, 2)}], [{b: [3]}])", "([{a: {x: 4}}], [{b: 5}])"]
    );
}

#[test]
fn optional_record_fields_survive_updates_without_shifting_other_rows() {
    let src = r#"my $xs:array {k:int,v?:list int}=[{k:1,}, {k:2,v:[]}, {k:3,v:[4,5]}]
my old = $xs
&xs[0]={k:5,v:[8]}
&xs[2]={k:4,}
say (old,$xs)
say ($xs[1],$xs[0],$xs[2])"#;
    assert_eq!(
        output(src),
        "([{k: 1}, {k: 2, v: []}, {k: 3, v: [4, 5]}], [{k: 5, v: [8]}, {k: 2, v: []}, {k: 4}])\n\
         ({k: 2, v: []}, {k: 5, v: [8]}, {k: 4})\n"
    );
}

#[test]
fn optional_keys_can_be_missing_from_every_element_of_an_inner_list() {
    let src = "my v:list (list {x?:int}) = [[{}, {x:7,}],[],[{}]]\nv";
    assert_eq!(run(src), ["[[{}, {x: 7}], [], [{}]]"]);
}

#[test]
fn a_later_annotation_can_supply_a_missing_column_through_a_call_or_an_empty_row() {
    let src = "my id x = x
my $xs = id [{}]
my v:array {x?:int} = $xs
&xs[0] = {x:7,}
(v,$xs)";
    assert_eq!(run(src), ["()", "([{}], [{x: 7}])"]);
    let src = "my $xs = [[]]
my v:list (list {x?:int}) = $xs
&xs = [[{}, {x:9,}]]
(v,$xs)";
    assert_eq!(run(src), ["()", "([[]], [[{}, {x: 9}]])"]);
}

#[test]
fn replacement_rows_can_all_have_a_field_or_all_omit_it() {
    let src = r#"my $xs:list {x?:int}=[{}]
&xs=[{x:7,}]
say $xs
&xs=[{}, {x:9,}]
say $xs
&xs=[{}]
say $xs"#;
    assert_eq!(output(src), "[{x: 7}]\n[{}, {x: 9}]\n[{}]\n");
}

#[test]
fn optional_field_checks_keep_types_and_require_an_exhaustive_match() {
    use yu_core::effect::nominal::syntax::Cause;
    use yu_core::recursive::branch::Error;
    let lib = Prelude::standard().unwrap();
    for (src, expected) in [
        (
            "my xs:list {x?:int}=[{},{x:true,}]",
            Cause::InconsistentTypes,
        ),
        (
            "my $xs:list {x?:int}=[{}]\n&xs[0]={x:true,}",
            Cause::InconsistentTypes,
        ),
        (
            "my xs:list {x?:int}=[{x:3,}]\nxs[0].x",
            Cause::Branch(Error::Inconsistent),
        ),
        (
            "my xs:list {x?:int}=[{x:3,}]\ncase xs: [] -> 0, [{x},..] -> x",
            Cause::NonExhaustiveCase,
        ),
        (
            "my xs:list {x:int}=[{x:3,}]\ncase xs[0]: {x=4} -> x",
            Cause::InconsistentTypes,
        ),
    ] {
        let issue = lib.compile_script(src.into()).err().expect(src);
        assert_eq!(issue.cause, expected, "{src}: {issue:?}");
    }
    for src in [
        "my xs:list {x?:int}=[{}]\ncase xs[1]: {x=1} -> x",
        "my $xs:array {x?:int}=[{}]\n&xs[1]={x:4,}",
    ] {
        assert!(
            matches!(
                compile(src).run(&mut Vec::new(), 64),
                Err(RunError::Abort(_))
            ),
            "{src}"
        );
    }
}

#[test]
fn map_and_fold_keep_missing_numeric_fields_in_their_original_rows() {
    let src = r#"my text = ["","0","-2","1.5","","100"]
my data = text.map: \s -> s.to_int
my step total x = case x:
    just n -> total+n
    nil -> total
say data
say: text.fold []: \acc s -> acc+[s.to_int]
say: (data[0],data[2],data[5],data.fold 0 step)"#;
    let rows = "[nil, just 0, just -2, nil, nil, just 100]\n";
    assert_eq!(
        output(src),
        format!("{rows}{rows}(nil, just -2, just 100, 98)\n")
    );
}

#[test]
fn map_runs_each_step_once_and_keeps_a_present_empty_payload() {
    let src = r#"my collect xs =
    xs.map: \x ->
        say x
        if x == 0: nil else if x == 1: just [] else: just [x,x+1]
say: collect []
my rows = collect [0,1,2]
say: (rows[0],rows[1],rows[2])"#;
    assert_eq!(output(src), "[]\n0\n1\n2\n(nil, just [], just [2, 3])\n");
}

#[test]
fn a_just_write_projects_once_and_does_not_move_other_payloads() {
    let source = "my make n =
    say: n
    just {k:n,extra:0}
my $xs:array (opt {k:int})=[nil,just {k:2,},nil]
my old = $xs
my i=1
&xs[i] = make 4
&xs[0] = $xs[i]
&xs[1] = nil
say: (old,$xs)
case $xs[0]: just v -> v.k, nil -> 0";
    assert_eq!(
        output(source),
        "4\n([nil, just {k: 2}, nil], [just {k: 4}, nil, nil])\n"
    );
    assert_eq!(run(source), ["()", "()", "()", "()", "4"]);

    let source = "my $xs:list (opt (opt {k:int}))=[nil,nil]
&xs[0] = just (just {k:4,x:8})
$xs";
    assert_eq!(
        run(source),
        ["()", "[opt::just(opt::just {k: 4}), opt::nil]"]
    );

    let lib = Prelude::standard().unwrap();
    for wrong in ["{k:false,x:1}", "{x:4,}"] {
        let src = format!("my $xs:list (opt {{k:int}})=[nil,nil]\n&xs[1] = just {wrong}");
        assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
    }
}

#[test]
fn changing_tags_replaces_only_the_target_array_row() {
    let src = r#"my $xs:array (opt (list int)) = [nil,just [],just [1,2],nil]
my old = $xs
&xs[0] = just [3,4]
&xs[2] = nil
say: ($xs,old)
say: ($xs[0],$xs[1],$xs[2],$xs[3])"#;
    assert_eq!(
        output(src),
        "([just [3, 4], just [], nil, nil], [nil, just [], just [1, 2], nil])\n(just [3, 4], just [], nil, nil)\n"
    );
}

#[test]
fn constructor_names_and_grouping_match_scalar_display_and_debug() {
    let src = r#"my xs = [just (just "x y"),just nil,nil]
say xs
say: "%?{xs}"
say: (xs[0],xs[1],xs[2])
struct token {id:int,label:str}
my ys = [nil,just (token {id:3,label:"z"})]
say ys
say ys[1]"#;
    assert_eq!(
        output(src),
        r#"[just(just "x y"), just nil, nil]
[opt::just(opt::just "x y"), opt::just opt::nil, opt::nil]
(just(just "x y"), just nil, nil)
[nil, just(token { id: 3, label: "z" })]
just(token { id: 3, label: "z" })
"#
    );
}

#[test]
fn nested_options_have_independent_offsets_and_resumptions() {
    let src = r#"use std::control::nondet::*
nondet::list: [1,2].map: \x -> if nondet::branch(): just x else: nil"#;
    assert_eq!(
        run(src),
        [
            "[[opt::just 1, opt::just 2], [opt::just 1, opt::nil], [opt::nil, opt::just 2], [opt::nil, opt::nil]]"
        ]
    );
}

#[test]
fn an_absent_payload_can_get_a_structural_layout_without_losing_its_row() {
    let src = r#"my collect n = (0..<n).fold [nil]: \a i -> a+[just [i]]
say: collect 0
say: collect 3
my $xs = [nil,nil]
&xs[0] = just (3,[1,2])
say: (builtin::length $xs,$xs[0],$xs[1])
my $rows = [{name:"",value:nil}]
&rows[0] = {name:"pt",value:just (2,[3])}
say: $rows[0].value"#;
    assert_eq!(
        output(src),
        "[nil]\n[nil, just [0], just [1], just [2]]\n(2, just (3, [1, 2]), nil)\njust (2, [3])\n"
    );
}

#[test]
fn tags_are_resolved_by_owner_and_payload_annotations_apply_at_each_leaf() {
    let src = r#"enum tagged 'a = nil | just 'a
my names = [tagged::nil,tagged::just 2]
say: "%?{names}"
my xs:array (std::data::opt::opt int) = [..["2","oops"].map: \s -> s.to_int]
say: (xs[0],xs[1])
my floats:list (opt float) = [just 1,nil,just 2.5]
say: (floats,floats[0])"#;
    assert_eq!(
        output(src),
        "[tagged::nil, tagged::just 2]\n(just 2, nil)\n([just 1.0, nil, just 2.5], just 1.0)\n"
    );
}

#[test]
fn nested_missing_values_use_their_own_window_when_a_suffix_is_taken() {
    let src = r#"my xs = [just [[just 2,nil],[nil]],nil,just [],just [[just 7]]]
case xs:
    [a,b,..rest] -> say: (a,b,rest,rest[1])
    _ -> say 0"#;
    assert_eq!(
        output(src),
        "(just [[just 2, nil], [nil]], nil, [just [], just [[just 7]]], just [[just 7]])\n"
    );
}

#[test]
fn an_empty_child_uses_the_actual_capture_at_each_call() {
    let src = r#"my create x =
    my $xs = [{k:0,v:nil},{k:1,v:nil}]
    &xs[0] = {k:2,v:just (x,[7])}
    $xs
say: create 1
say: create (2,[3])
say: create [4,5]"#;
    assert_eq!(
        output(src),
        concat!(
            "[{k: 2, v: just (1, [7])}, {k: 1, v: nil}]\n",
            "[{k: 2, v: just ((2, [3]), [7])}, {k: 1, v: nil}]\n",
            "[{k: 2, v: just ([4, 5], [7])}, {k: 1, v: nil}]\n"
        )
    );
}

#[test]
fn captured_payloads_follow_the_selected_tuple_or_list_element() {
    let src = r#"my extract pair =
    my $rows = [nil,nil]
    &rows[1] = just pair.0[0]
    $rows
say: extract ([[1,2],[4]],5)
say: extract ([(3,[4])],9)"#;
    assert_eq!(output(src), "[nil, just [1, 2]]\n[nil, just (3, [4])]\n");
    let lib = Prelude::standard().unwrap();
    for invalid in [
        src.replace("pair.0[0]", "pair.2"),
        src.replace("([[1,2],[4]],5)", "9"),
    ] {
        assert!(
            lib.compile_script(invalid.clone().into()).is_err(),
            "{invalid}"
        );
    }
}

#[test]
fn resolving_an_empty_payload_preserves_columns_and_invariant_types() {
    for (new, expected) in [
        (
            "{key:1,v:just [3],other:1}",
            "{key: 1, other: 1, v: opt::just [3]}",
        ),
        ("{other:1,v:just [3]}", "{other: 1, v: opt::just [3]}"),
        (
            "{key:1,v:just (2,3),other:1}",
            "{key: 1, other: 1, v: opt::just (2, 3)}",
        ),
    ] {
        let src =
            format!("my $xs = [{{key:0,v:nil}}]\nmy before = $xs\n&xs[0] = {new}\n(before,$xs)");
        assert_eq!(
            run(&src),
            ["()", &format!("([{{key: 0, v: opt::nil}}], [{expected}])")],
            "{src}"
        );
    }
    let lib = Prelude::standard().unwrap();
    for src in [
        "my $xs = [nil,nil]\n&xs[0] = just [1]\n&xs[1] = just (2,3)",
        "my f x =\n    my $xs = [nil,nil]\n    &xs[0] = just x\n    &xs[1] = just 4\n    $xs\nsay: f [3,4]",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn repeated_replacements_do_not_shift_neighbors_or_a_saved_copy() {
    let src = r#"my item i =
    if std::int::mod(i,4) == 0: nil
    else:
        my len = std::int::mod(i,5)
        just: (0..<len).map: \j -> if std::int::mod(j,3) == 1: nil else: just (i+j)
my $xs:array (opt (list (opt int))) = [..(0..<67).map item]
my old = $xs
for k in 0..<109: &xs[std::int::mod(31*k+3,67)] = item(k+1)
for i in 0..<67: say: (old[i],$xs[i])"#;
    fn show(i: usize) -> String {
        if i.is_multiple_of(4) {
            return "nil".into();
        }
        let row = (0..i % 5)
            .map(|j| {
                if j % 3 == 1 {
                    "nil".into()
                } else {
                    format!("just {}", i + j)
                }
            })
            .collect::<Vec<_>>()
            .join(", ");
        format!("just [{row}]")
    }
    let mut indices: Vec<_> = (0..67).collect();
    for k in 0..109 {
        indices[(31 * k + 3) % 67] = k + 1;
    }
    let expected: String = indices
        .into_iter()
        .enumerate()
        .map(|(i, k)| format!("({}, {})\n", show(i), show(k)))
        .collect();
    assert_eq!(output(src), expected);
}

#[test]
fn a_list_and_an_opt_have_distinct_types_even_with_matching_offsets() {
    let lib = Prelude::standard().unwrap();
    for bad in [
        "my xs:list (opt int) = [[1],[]]",
        "my xs:list (list int) = [nil,just 2]",
        "my xs:array (opt int) = [just true,nil]",
        "my $xs:array (opt int) = [just 2,nil]\n&xs[0] = just true",
        "my xs:list (opt int) = [just 1,nil,just true]",
    ] {
        assert!(lib.compile_script(bad.into()).is_err(), "{bad}");
    }
    // LiteralCasts (§10): absent an expected element type the literal
    // may retain both scalar types. A missing row does not pick one.
    assert_eq!(
        output("say [just 1,nil,just true]"),
        "[just 1, nil, just true]\n"
    );
    for src in [
        "[nil,just 4][2]",
        "my xs:list (opt int) = []\nxs[0]",
        "my $xs:array (opt int) = [nil]\n&xs[1] = just 4",
    ] {
        assert!(
            matches!(
                compile(src).run(&mut Vec::new(), 64),
                Err(RunError::Abort(_))
            ),
            "{src}"
        );
    }
}

#[test]
fn a_captured_read_does_not_supply_a_row_missing_its_siblings() {
    let body = r"enum B = red int | end
my build i = {id:i,x:B::red i}
my v:list {id:int,x:B} = [build 1,build 2]
my $w = v
my get i =
    my f() = case $w[i].x: B::red n -> n, B::end -> 0
    f()";
    assert_eq!(run(&format!("{body}\n(get 0,get 1)")), ["(1, 2)"]);
    let edited = body.replace("my get", "my k = 1\n&w[k] = build 3\nmy get");
    assert_eq!(run(&format!("{edited}\n(get 0,get 1)")), ["()", "(1, 3)"]);
}

#[test]
fn a_captured_read_reopens_the_nominal_child_even_in_an_unused_function() {
    use yu_core::effect::nominal::syntax::Cause;
    use yu_core::recursive::branch::Error;

    let lib = Prelude::standard().unwrap();
    let src = r"struct P {n:int}
struct R {p:P}
my build i = {id:i,x:R {p:P {n:i}}}
my v:list {id:int,x:R} = [build 1,build 2]
my $w = v
my k = 1
&w[k] = build 3
my get i:int = $w[i].x.p.n";
    assert_eq!(run(&format!("{src}\n(get 0,get 1)")), ["()", "(1, 3)"]);
    let bad = src.replace("get i:int", "get i:str");
    let issue = lib
        .compile_script(format!("{bad}\n9").into())
        .err()
        .unwrap();
    assert_eq!(issue.cause, Cause::Branch(Error::Inconsistent));
}
