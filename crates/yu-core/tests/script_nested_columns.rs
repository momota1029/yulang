#![cfg(feature = "syntax")]
//! Nested immutable sequences use one length column at each list edge.
//! These tests enter through the public checker and run the actual VM.
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{RunError, Script},
};

#[path = "script_nested_columns/constructors.rs"]
mod constructors;
#[path = "script_nested_columns/optional.rs"]
mod optional;

fn compile(source: &str) -> Script {
    Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"))
}

fn run(source: &str) -> Vec<String> {
    compile(source)
        .run(&mut Vec::new(), 64)
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"))
}

#[test]
fn empty_records_keep_one_index_per_row_across_maps_patterns_and_writes() {
    let src = r"my id x=x
my xs=[{},{}].map id
(xs,xs[0],builtin::length xs)
case xs: [{},..rest] -> rest, [] -> []";
    assert_eq!(run(src), ["([{}, {}], {}, 2)", "[{}]"]);
    assert_eq!(run(r"[{},{}].fold []: \a x -> a+[x]"), ["[{}, {}]"]);
    let src = "my $ys:array (list {})=[[{}],[],[{},{}]]\n&ys[0]=[{},{}]\n$ys";
    assert_eq!(run(src), ["()", "[[{}, {}], [], [{}, {}]]"]);
    let src = "my xs:list ({},float)=[({},7),({},8)]\nxs[1]";
    assert_eq!(run(src), ["({}, 8.0)"]);
    for src in [
        "my id x=x\nmy xs=[{},{}].map id\nxs[2]",
        "my $xs:list {}=[{},{}]\n&xs[2]={}",
    ] {
        let err = compile(src).run(&mut Vec::new(), 32).unwrap_err();
        assert!(
            matches!(err, RunError::Abort(msg)
            if &*msg == "index 2 out of bounds for length 2"),
            "{src}"
        );
    }
}

#[test]
fn a_missing_optional_field_can_be_added_to_initially_empty_records() {
    let src = "my id x=x
my $xs:list {x?:any}=[{},{}].map id
my old = $xs
&xs[1]={x:(3,4),}
(old,$xs)";
    assert_eq!(run(src), ["()", "([{}, {}], [{}, {x: (3, 4)}])"]);
    let prelude = Prelude::standard().unwrap();
    for src in [
        "my xs=[{}]\nmy v:list {x:int}=xs",
        "my xs:list {}=[{}]\nmy v:list {x?:any}=xs",
        "my xs:list {x:int}=[{x:3,}]\nmy v:list {}=xs",
    ] {
        assert!(prelude.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn disjoint_rows_keep_their_own_fields_without_a_declared_view() {
    let source = r#"my id x = x
my xs = [{x:1,}, {y:2,}, {x:3,y:4}].map id
my get r = case r: {x=0,y=0} -> (x,y)
(xs,xs.map get)"#;
    assert_eq!(
        run(source),
        ["([{x: 1}, {y: 2}, {x: 3, y: 4}], [(1, 0), (0, 2), (3, 4)])"]
    );

    let changed = r#"my id x = x
my $xs = [{x:1,}, {y:2,}, {x:3,y:4}].map id
my before = $xs
&xs[1] = {x:3,y:4}
(before,$xs)"#;
    assert_eq!(
        run(changed),
        [
            "()",
            "([{x: 1}, {y: 2}, {x: 3, y: 4}], [{x: 1}, {x: 3, y: 4}, {x: 3, y: 4}])"
        ]
    );

    // A missing leaf cannot supply a representation for a later value.
    assert_eq!(
        run("[{x:1,}, {}, {x:(1,true),}]"),
        ["[{x: 1}, {}, {x: (1, true)}]"]
    );
    assert_eq!(
        run("[{x:1,}, {y:4,}, {x:[7],}]"),
        ["[{x: 1}, {y: 4}, {x: [7]}]"]
    );
}

#[test]
fn prefixes_are_in_units_of_each_child_including_empty_rows() {
    let src = r#"pub pick(i:int, xs:list (list (list int))) = xs[i]
my xs = [[[1,2],[],[3]],[],[[4],[5,6]]]
[2,0,2,1,1,0].map: \i -> pick i xs
xs[2][1][1]
xs.map: \m -> m.map: \row -> row+[7]
(xs+xs)[3][1]"#;
    assert_eq!(
        run(src),
        [
            "[[[4], [5, 6]], [[1, 2], [], [3]], [[4], [5, 6]], [], [], [[1, 2], [], [3]]]",
            "6",
            "[[[1, 2, 7], [7], [3, 7]], [], [[4, 7], [5, 6, 7]]]",
            "[]",
        ]
    );
}

#[test]
fn arbitrary_depth_and_mixed_product_fields_have_independent_paths() {
    let src = r#"struct reading {label:str, m:list (list float)}
my rows = [reading {label:"a", m:[[1.0,2.0],[]]},reading {label:"b", m:[[3.0]]}]
(rows[1].label,rows[1].m,rows[0].m[1])
my pairs = [([],["a"]),([[2],[3,4]],["q","r"]),([[]],[])]
(pairs[2],pairs[1],pairs[0])
my four = [[[[1,2]],[[3],[4,5]],[]],[[[6,7]]]]
(four[1],four[0][1][1])
my five = [[[[[1]]]], [], [[[[2,3],[4]]]]]
five[2][0][0]"#;
    assert_eq!(
        run(src),
        [
            r#"("b", [[3.0]], [])"#,
            r#"(([[]], []), ([[2], [3, 4]], ["q", "r"]), ([], ["a"]))"#,
            "([[[6, 7]]], [4, 5])",
            "[[2, 3], [4]]",
        ]
    );
}

#[test]
fn repeated_named_columns_follow_the_actual_width_of_each_hole() {
    let src = r#"struct reading {tag: str, samples: list int}
my take(xs: list (bool, reading, _, reading)) =
    my (flag, a, payload, b) = xs[0]
    (flag, a.tag, payload, b.samples)
my both a b = (take [(true, a, 2, b)], take [(false, b, (3, 4), a)])
my a = reading {tag: "a", samples: [1, 2]}
my b = reading {tag: "b", samples: [3]}
both a b"#;
    assert_eq!(
        run(src),
        [r#"((true, "a", 2, [3]), (false, "b", (3, 4), [1, 2]))"#]
    );
}

#[test]
fn anonymous_rows_use_keys_at_every_depth_in_lists_and_arrays() {
    let src = r#"my row = {values:[1.0],present:[true]}
my out = [row,{present:[],values:[]}]
(out[0].values,out[0].present[0],out[1].values)
my rows:array {values:list (list int),meta:{ok:bool,name:str}} =
    [{meta:{name:"z",ok:true},values:[[],[1,3]]},{values:[],meta:{ok:false,name:"x"}}]
my take (xs:list {meta:{name:str,ok:bool},values:list (list int)}) i = xs[i]
((take rows 0).meta.name,rows[0].values[1],(take rows 1).meta.ok)
my single = [{v:[1],},{v:[2],}]
single[1].v"#;
    assert_eq!(
        run(src),
        ["([1.0], true, [])", r#"("z", [1, 3], false)"#, "[2]"]
    );
}

#[test]
fn anonymous_row_updates_preserve_aliases_and_quote_nested_strings() {
    let src = r#"type observation = {values:list int,id:str}
my empty:array observation = []
my $a:array observation = [{id:"q",values:[5,6]},{values:[4],id:"x"}]
my old = $a
&a[0] = {values:[7],id:"r"}
say: (empty,$a[0],$a[1].values,old[0].values)
say: [{z:"x",v:["abc"]},{v:[],z:"y"}]
say: [{a:1,b:2},{a:3,}]"#;
    let mut out = Vec::new();
    compile(src).run(&mut out, 64).unwrap();
    assert_eq!(
        String::from_utf8(out).unwrap(),
        r#"([], {id: "r", values: [7]}, [4], [5, 6])
[{v: ["abc"], z: "x"}, {v: [], z: "y"}]
[{a: 1, b: 2}, {a: 3}]
"#
    );
}

#[test]
fn anonymous_rows_in_maps_and_accumulators_do_not_replay_steps() {
    for (src, expected) in [
        (
            r#"my collect xs =
    xs.map: \x ->
        say x
        {name:"label",key:x,inner:{xs:[x],}}
say: collect []
my ans = collect [1,2]
say: ans[1].inner.xs[0]
say: ans[0]"#,
            "[]\n1\n2\n2\n{inner: {xs: [1]}, key: 1, name: \"label\"}\n",
        ),
        (
            r#"my step acc n =
    say n
    {data:acc.data+[{id:n,values:[n]}],total:acc.total+n}
my collect xs = xs.fold {data:[],total:0} step
say: collect []
my a = collect [2,3]
say: (a.data[1].values,a.total)"#,
            "{data: [], total: 0}\n2\n3\n([3], 5)\n",
        ),
        (
            r#"my accum ys =
    my step s x =
        say x
        {id:x.i, rows:s.rows+[x.v]}
    ys.fold {id:0,rows:[]} step
my a = accum [{v:[1],i:1},{v:[2,3],i:2}]
say: a.rows[1]"#,
            "{i: 1, v: [1]}\n{i: 2, v: [2, 3]}\n[2, 3]\n",
        ),
    ] {
        let mut out = Vec::new();
        compile(src).run(&mut out, 128).unwrap();
        assert_eq!(out, expected.as_bytes(), "{src}");
    }
}

#[test]
fn anonymous_columns_keep_field_names_scalar_types_and_nominal_boundaries() {
    let lib = Prelude::standard().unwrap();
    for src in [
        r#"my a:list {x:int,y:str} = [{x:"str",y:3}]"#,
        r#"my a:list {x:int,y:str} = [{z:"str",x:3}]"#,
        "my a = [{x:1,},{x:2,}]\na[0].missing",
        "my $a:list {x:int,y:list int} = [{x:1,y:[2]}]\n&a[0] = {x:4,z:[5]}",
        "struct row {x:int,y:list int}\nmy a:list row = [{x:4,y:[5]}]",
        "struct row {x:int,y:list int}\nmy a:list {x:int,y:list int} = [row {x:4,y:[5]}]",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
    for src in ["[{v:[1],}][1].v", "[{v:[1],}][0].v[1]"] {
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
fn annotations_and_siblings_complete_unpinned_empty_leaves_only() {
    let src = r#"my xs:list (list (list int)) = [[],[]]
my ys:array (array (array float)) = [[]]
my zs = [[[[1]]],[[]],[[[],[7]]]]
(xs,ys,zs[1],zs[2])
my $more:list (list (list int)) = []
&more = $more + [[],[[1],[2,3]]]
$more"#;
    assert_eq!(
        run(src),
        [
            "([[], []], [[]], [[]], [[[], [7]]])",
            "()",
            "[[], [[1], [2, 3]]]"
        ]
    );
}

#[test]
fn spreading_columns_gives_each_copied_field_a_fresh_element_type() {
    let start = r#"my x:list (int,int)=[(1,2)]
my y:list (int,str)=[(3,"s")]
"#;
    for expr in ["[..x,..y]", "[..x]+[..y]", "[..[..x],..[..y]]"] {
        let src = format!("{start}my zs={expr}\n(x,zs,y)");
        assert_eq!(
            run(&src),
            [r#"([(1, 2)], [(1, 2), (3, "s")], [(3, "s")])"#],
            "{src}"
        );
    }
    let lib = Prelude::standard().unwrap();
    for expr in ["x+y", "[x,y]"] {
        let src = format!("{start}{expr}");
        assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
    }
}

#[test]
fn pinning_or_writing_a_spread_column_leaves_the_source_unchanged() {
    let source = r#"my x:list {n:int}=[{n:1,}]
my ys:list {n:float}=[..x]
my $zs=[..x,..x]
&zs[0]={n:"second",}
(x,ys,$zs)"#;
    assert_eq!(
        run(source),
        ["()", r#"([{n: 1}], [{n: 1.0}], [{n: "second"}, {n: 1}])"#]
    );
}

#[test]
fn spread_rest_and_balanced_halves_use_one_row_window() {
    let src = r#"my xs:array (array (array int)) = [[[1],[2,3]],[],[[4],[],[5,6]]]
my ys:array (array (array int)) = [[], ..xs, [[7]]]
case ys: [a,..rest,b] -> (a,rest,b), _ -> ([],[],[])
case std::data::list::view_raw xs:
    std::data::list::list_view::empty -> ([],[])
    std::data::list::list_view::leaf x -> ([],[x])
    std::data::list::list_view::node(a,b) -> (a,b)"#;
    assert_eq!(
        run(src),
        [
            "([], [[[1], [2, 3]], [], [[4], [], [5, 6]]], [[7]])",
            "([[[1], [2, 3]]], [[], [[4], [], [5, 6]]])",
        ]
    );
}

#[test]
fn indexed_replacement_reads_old_boundaries_and_preserves_aliases() {
    let src = r#"my $x:array (array (array int)) = [[[1],[2,3]],[],[[4]]]
my original = $x
&x[1] = [[7,8],[]]
&x[0] = []
&x[2] = $x[1]
($x,original)
my $y = [([[1],[2,3]],[true]),([[4]],[])]
&y[0] = ([],[true,false])
$y"#;
    assert_eq!(
        run(src),
        [
            "()",
            "()",
            "()",
            "([[], [[7, 8], []], [[7, 8], []]], [[[1], [2, 3]], [], [[4]]])",
            "()",
            "[([], [true, false]), ([[4]], [])]",
        ]
    );
}

#[test]
fn incompatible_shapes_and_pinned_elements_stay_rejected() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "my x:list (list (list int)) = [[[1.0]]]\nx",
        "my x:list (list int) = [[1]]\nmy y:list (list float) = [[1.0]]\n[x,y]",
        "my a:list int = []\nmy b:list (list (list int)) = [a]\nb",
        "my x:array (array (array int)) = [[[1]]]\nmy y:list (list (list int)) = x",
        "my $x:list (list (list int)) = [[[1]]]\n&x[0] = [[true]]",
        "my $x = [[[1]]]\n&x[0] = [2]",
        "my x:list (list (list int)) = [[1],[[2]]]\nx",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn bounds_errors_abort_at_the_dimension_being_indexed() {
    for src in [
        "[[[1]],[]][2]",
        "[[[1]],[]][1][0]",
        "[[[1]],[]][0][0][-1]",
        "my $x = [[[1]],[]]\n&x[2] = [[4]]",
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
fn empty_arguments_acquire_the_layout_of_a_recursive_extension() {
    let src = r#"my records i a =
    if i==4: a
    else: records (i+1) (a+[{x:i,y:i+2}])
my chunks i a =
    if i==4: a
    else: chunks (i+1) (a+[[i]])
my options i a =
    if i==4: a
    else: options (i+1) (a+[just i])
my seed=[]
(records 1 seed)[1].y
case chunks 1 seed: [x,..] -> x, _ -> [9]
options 1 seed
records 4 seed
seed"#;
    assert_eq!(
        run(src),
        [
            "4",
            "[1]",
            "[opt::just 1, opt::just 2, opt::just 3]",
            "[]",
            "[]"
        ]
    );
}

#[test]
fn a_recursive_reply_outgrows_its_empty_column_seed() {
    let src = r#"my build i a f=if i==0: a else: f (build (i-1) a f) i
my rows=build 3 [] (\a v -> a+[(v,v*10)])
case rows: [x,..] -> x, _ -> rows[2]
case rows: [_,_,_] -> true, _ -> false
my opts=build 3 [] (\a v -> a+[just v])
opts[0]
opts.map (\x -> x)
my empty=build 0 [] (\a v -> a+[[v]])
case empty: [] -> true, _ -> false"#;
    assert_eq!(
        run(src),
        [
            "(1, 10)",
            "true",
            "opt::just 1",
            "[opt::just 1, opt::just 2, opt::just 3]",
            "true"
        ]
    );
}

#[test]
fn matching_a_tree_fold_reads_the_returned_rows() {
    let src = r#"use std::data::map::*
my lt x y=x<y
my m=from_list lt [(3,30),(1,10),(2,20)]
my rows=fold m [] (\acc p -> acc+[{x:p.0, y:p.1}])
case rows: [x,..] -> x, _ -> rows[2]
my chunks=fold m [] (\acc p -> acc+[[p.0]])
case chunks: [x,..] -> x, _ -> chunks[2]"#;
    assert_eq!(run(src), ["{x: 1, y: 10}", "[1]"]);
}

#[test]
fn folds_choose_nested_columns_before_snapshotting_the_empty_seed() {
    let src = r#"my append acc i = acc+[[[i],[],[i+1]]]
my empty = []
(0..<2).fold empty append
(0..<0).fold [] append
my partial = (1..<3).fold []
partial append
(0..<3).fold empty (\a i -> a+[i])
my collect n seed step = (0..<n).fold seed step
my both (a,b) i = (a+[[i]],b+[(i,[i+1])])
collect 2 ([],[]) both
(0..<2).fold [] (\a i -> a+[(i,[[i]])])"#;
    assert_eq!(
        run(src),
        [
            "[[[0], [], [1]], [[1], [], [2]]]",
            "[]",
            "[[[1], [], [2]], [[2], [], [3]]]",
            "[0, 1, 2]",
            "([[0], [1]], [(0, [1]), (1, [2])])",
            "[(0, [[0]]), (1, [[1]])]",
        ]
    );
}

#[test]
fn a_named_tuple_append_joins_fresh_rows_and_preserves_nested_element_constraints() {
    let lib = Prelude::standard().unwrap();
    let add = "my add acc i = acc+[(i,[i])]";
    for body in [
        "add [(1,[2],3)] 2",
        "my push = add [(1,[2],3)]\npush 2",
        "[2].fold [(1,[2],3)] add",
    ] {
        assert_eq!(
            run(&format!("{add}\n{body}")),
            ["[(1, [2], 3), (2, [2])]"],
            "{body}"
        );
    }
    for src in [
        "my add acc i = acc+[(i,[i])]\nmy xs=add [(1,[2],3)] 2\nxs[0].0",
        r"my add acc i = acc+[(i,[i])]
my xs=add [(1,[2],3)] 2
xs.map (\p -> p.0)",
        "my add acc i = acc+[(i,[i])]\nmy a:list (int,list int,int)=[(1,[2],3)]\nadd a 2",
        "my add acc i = acc+[(i,[i])]\nmy xs:list (int,list str) = []\nadd xs 2",
        "my add acc i = acc+[[[i]]]\nmy xs:list int = []\n(0..<3).fold xs add",
        "my add acc i = acc+[[[i]]]\n(0..<3).fold [[1]] add",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn a_partial_append_keeps_both_demands_on_the_remaining_argument() {
    let lib = Prelude::standard().unwrap();
    for body in ["if b: x else: (x,2)", "if b: (2,x) else: x"] {
        let src =
            format!("my f (b:bool) a x=a+[{body}]\nmy xs:list (int,int)=[]\npub g=f false xs");
        let (_, types) = lib.inspect_script(format!("{src}\n42").into()).unwrap();
        assert_eq!(
            types,
            [("g".to_owned(), Some("never -> list (int, int)".to_owned()))]
        );
        for call in ["g 2", "g (2,3)", "my unused()=g 2\n42"] {
            let code = format!("{src}\n{call}");
            assert!(lib.compile_script(code.clone().into()).is_err(), "{code}");
        }
    }
    let src = r"my f (b:bool) a x=a+[if b: x else: (x,2)]
my xs:list (any,int)=[]
my g=f false xs
g (2,3)";
    assert_eq!(run(src), ["[((2, 3), 2)]"]);
}

#[test]
fn two_optional_depths_leave_a_nil_input_with_a_never_payload() {
    let lib = Prelude::standard().unwrap();
    for (tail, result) in [
        ("int", "int"),
        ("(int,int)", "(int, int)"),
        ("(list int)", "(list int)"),
    ] {
        let src = format!("my f a x=a+[x]+[just x]\nmy xs:list (opt (opt {tail}))=[]\npub g=f xs");
        let (script, ty) = lib.inspect_script(format!("{src}\ng nil").into()).unwrap();
        assert_eq!(
            ty,
            [(
                "g".to_owned(),
                Some(format!("opt never -> list (opt (opt {result}))"))
            )]
        );
        assert_eq!(
            script.run(&mut Vec::new(), 64).unwrap(),
            ["[opt::nil, opt::just opt::nil]"]
        );
        for bad in [
            "g (just 2)",
            "my unused()=g (just nil)\n42",
            "[just 2].map g",
            "f xs (just nil)",
        ] {
            let code = format!("{src}\n{bad}");
            assert!(lib.compile_script(code.as_str().into()).is_err(), "{code}");
        }
    }
    let any = "my f a x=a+[x]+[just x]\nmy xs:list (opt (opt any))=[]\npub g=f xs";
    let (script, ty) = lib
        .inspect_script(format!("{any}\ng (just (just 2))").into())
        .unwrap();
    assert_eq!(
        ty,
        [(
            "g".to_owned(),
            Some("opt (opt any) -> list (opt (opt any))".to_owned())
        )]
    );
    assert_eq!(
        script.run(&mut Vec::new(), 64).unwrap(),
        ["[opt::just(opt::just 2), opt::just opt::just(opt::just 2)]"]
    );
    assert!(
        lib.compile_script(format!("{any}\ng (just 2)").into())
            .is_err()
    );
}

#[test]
fn a_fold_keeps_mixed_payloads_and_consumes_each_element_once() {
    for (expr, expected) in [
        (
            "if i==2: just i else: just [i]",
            "[opt::just 2, opt::just [3], opt::just [4], opt::just 2]",
        ),
        (
            "if i==2: just [] else: just [(i,i)]",
            "[opt::just [], opt::just [(3, 3)], opt::just [(4, 4)], opt::just []]",
        ),
    ] {
        for step in ["step", r"(\a i -> a+[BODY])"] {
            let code = format!(
                "my a:list (opt any)=[]\nmy step a i=a+[{expr}]\n[2,3,4,2].fold a {}",
                step.replace("BODY", expr)
            );
            assert_eq!(run(&code), [expected], "{code}");
        }
    }
    let trace = r"my a:list (opt any)=[]
my step a i =
    say: i
    a+[if i==2: just i else: just (i,i)]
[2,3,4,2].fold a step";
    let mut out = Vec::new();
    let roots = compile(trace).run(&mut out, 64).unwrap();
    assert_eq!(out, b"2\n3\n4\n2\n");
    assert_eq!(
        roots,
        ["[opt::just 2, opt::just (3, 3), opt::just (4, 4), opt::just 2]"]
    );
    let src = r"my xs:list any=[]
my f (b:bool) a x=a+[if b: x else: (x,2)]
my h x=f false xs x
[2,3].map h";
    assert_eq!(run(src), ["[[(2, 2)], [(3, 2)]]"]);
    let lib = Prelude::standard().unwrap();
    for other in ["[i]", "{x:i,y:i}"] {
        let code = format!(
            "my a:list (opt int)=[]\nmy step a i=a+[if i==2: just i else: just {other}]\n[2,3,4,2].fold a step"
        );
        assert!(lib.compile_script(code.clone().into()).is_err(), "{code}");
    }
}

#[test]
fn appending_a_mixed_row_to_an_array_requires_a_fresh_array_for_assignment() {
    let src = r"my $a:array (opt any)=[]
for i in [2,3,4,2]: &a=$a+[if i==2: just i else: just (i,i)]
$a";
    let lib = Prelude::standard().unwrap();
    assert!(lib.compile_script(src.into()).is_err());
    let copy = src
        .replace("&a=$a", "&a=[..($a")
        .replace("]\n$a", "])]\n$a");
    assert_eq!(
        run(&copy),
        [
            "()",
            "[opt::just 2, opt::just (3, 3), opt::just (4, 4), opt::just 2]"
        ]
    );
}

#[test]
fn generic_folds_specialize_from_the_item_without_running_it_twice() {
    let source = r#"my flatten ms = ms.fold [] (\acc m -> acc+m)
my copy xs = xs.fold [] (\acc x -> acc+[x])
my wrap xs = xs.fold [] (\acc x -> acc+[(x,[x])])
my observe xs =
    my $count = 0
    my ys = xs.fold []: \acc x ->
        &count = $count+1
        acc+[x]
    ($count,ys)
my empty: list (list int) = []
observe empty
observe [[1]]
observe [[1],[3,4],[]]
flatten [[[1]],[],[[3],[1,2]]]
copy [[[1]],[],[[3],[1,2]]]
copy [1,2]
copy [(true,[2]),(false,[1,3])]
wrap [[1],[2]]
my batches:list (list (list int)) = []
(flatten batches)+[[5]]"#;
    assert_eq!(
        run(source),
        [
            "(0, [])",
            "(1, [[1]])",
            "(3, [[1], [3, 4], []])",
            "[[1], [3], [1, 2]]",
            "[[[1]], [], [[3], [1, 2]]]",
            "[1, 2]",
            "[(true, [2]), (false, [1, 3])]",
            "[([1], [[1]]), ([2], [[2]])]",
            "[[5]]",
        ]
    );
}

#[test]
fn specializing_an_empty_seed_never_reopens_a_pinned_collection() {
    let lib = Prelude::standard().unwrap();
    for body in [
        "my y:array (list int) = copy x",
        "my y:list (array int) = copy x",
        "my y:list (list float) = copy x",
        "my a:list int = []\nmy y = x.fold a (\\b v -> b+[v])",
    ] {
        let src = format!(
            "my copy xs = xs.fold [] (\\a x -> a+[x])\nmy x:list (list int) = [[1],[2]]\n{body}\ny"
        );
        assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
    }
}

#[test]
fn named_handlers_join_empty_results_at_each_call_site() {
    let src = r#"use std::control::nondet::*
my pairs = nondet::list:
    my x = each [1,2]
    guard (x == 1)
    (x, x+1)
my numbers = nondet::list:
    my x = each [3,4]
    guard (x > 3)
    x
my nested = nondet::list:
    my x = each [5,6]
    guard (x == 6)
    [x,x]
(pairs,numbers,nested)"#;
    assert_eq!(run(src), ["([(1, 2)], [4], [[6, 6]])"]);
}

#[test]
fn empty_folds_in_distinct_handler_calls_keep_their_own_columns() {
    let src = r#"use std::control::nondet::*
my collect xs = xs.fold [] (\acc x -> acc+[x])
my pairs = nondet::list:
    my x = each [0,1,2]
    guard (x < 2)
    collect ((0..<x).map (\i -> (x,[i])))
my nested = nondet::list:
    my x = each [0,1,2]
    guard (x > 0)
    collect [[x],[]]
(pairs,nested)"#;
    assert_eq!(run(src), ["([[], [(1, [0])]], [[[1], []], [[2], []]])"]);
}

#[test]
fn a_fold_recovers_the_declared_record_and_its_nested_columns() {
    let src = r#"struct obs { id:int, values:list int }
my push acc i = acc+[obs {id:i,values:[i,i+1]}]
my xs = (0..<3).fold [] push
(xs[2].id,xs[2].values)
my ys = [4,5].fold [] (\a i -> a+[obs {id:i,values:[]}])
(ys[1].id,ys[1].values)
my initial = []
my zs = (7..<7).fold initial push
(zs+xs)[0].values
my f = (6..<7).fold []
(f push)[0].values
(0..<3).fold initial (\a i -> a+[i])"#;
    assert_eq!(
        run(src),
        ["(2, [2, 3])", "(5, [])", "[0, 1]", "[6, 7]", "[0, 1, 2]"]
    );
}

#[test]
fn a_demanded_list_keeps_products_at_every_depth() {
    let src = r#"my step (n,rows) i = (n+i,rows+[[(i,[i+1])]])
(2..<4).fold (0,[]) step
my nested a i = a+[((i,i+1),[(i,[i])])]
[3,4].fold [] nested"#;
    assert_eq!(
        run(src),
        [
            "(5, [[(2, [3])], [(3, [4])]])",
            "[((3, 4), [(3, [3])]), ((4, 5), [(4, [4])])]",
        ]
    );
}

#[test]
fn a_record_layout_keeps_its_owner_and_fixed_fields() {
    let lib = Prelude::standard().unwrap();
    let declarations = r#"struct obs {id:int, values:list int}
struct other {id:int, values:list int}
my push acc i = acc+[obs {id:i,values:[i]}]
"#;
    for body in [
        "my seed:list other = []\n(0..<0).fold seed push",
        "my seed:list int = []\n(0..<1).fold seed push",
        "my y:list other = (0..<2).fold [] push\ny",
        "my y = (0..<2).fold [] push\ny+[other {id:1,values:[]}]",
        "my y = (0..<2).fold [] push\ny+[obs {id:1,values:[true]}]",
        "my y:array obs = (0..<2).fold [] push\ny",
        "my y:list (list (int,int,int)) = []\ny.fold [] (\\a x -> a+[x]+[[(1,2)]])",
    ] {
        let src = format!("{declarations}{body}");
        assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
    }
}

#[test]
fn staged_and_polymorphic_folds_initialize_every_tuple_slot() {
    let src = r#"struct obs {id:int,values:list int}
my add (n,rows) i = (n+i,rows+[obs {id:i,values:[i+1]}])
my start = (2..<5).fold (0,[])
my (n,ys) = start add
(n,ys[0].id,ys[2].values)
my pair = (0,[])
my (s,zs) = [2,1].fold pair add
(s,zs[1].id)
my collect xs = xs.fold ([],[]) (\(a,b) x -> (a+[x],b+[[x]]))
collect [1,2]
collect [[1],[2,3]]
my copies n x = (0..<n).fold [] (\a _ -> a+[x])
copies 2 true
copies 2 [[1],[2,3]]
(copies 2 (obs {id:3,values:[4]}))[1].id"#;
    assert_eq!(
        run(src),
        [
            "(9, 2, [5])",
            "(3, 1)",
            "([1, 2], [[1], [2]])",
            "([[1], [2, 3]], [[[1]], [[2, 3]]])",
            "[true, true]",
            "[[[1], [2, 3]], [[1], [2, 3]]]",
            "3",
        ]
    );
}

#[test]
fn a_higher_order_fold_visits_each_element_once_and_never_reads_an_empty_input() {
    let src = r#"struct obs {id:int,values:list int}
my collect xs f = xs.fold [] f
my observe xs =
    my $visits = 0
    my add a i =
        &visits = $visits+1
        a+[obs {id:i,values:[$visits]}]
    my rows = collect xs add
    ($visits,rows.map (\r -> (r.id,r.values)))
observe (3..<2)
observe (3..3)
observe ((-2)..<1)
observe []
observe [7,4,1]"#;
    assert_eq!(
        run(src),
        [
            "(0, [])",
            "(1, [(3, [1])])",
            "(3, [(-2, [1]), (-1, [2]), (0, [3])])",
            "(0, [])",
            "(3, [(7, [1]), (4, [2]), (1, [3])])",
        ]
    );
}

#[test]
fn a_forwarded_step_can_read_the_accumulator_before_extending_it() {
    let src = r#"struct obs {id:int,values:list int}
my collect xs f = xs.fold [] f
my step by a i =
    my prev = if i == 0: 0 else: a[i-1].id
    a+[obs {id:prev+by,values:[i]}]
my zs = collect (0..<4) (step 2)
(zs[3].id,zs[3].values)
my first a row =
    if builtin::length a == 0: a+[row]
    else: a+[a[0]]
my rows = collect zs first
(rows[2].id,rows[2].values)
collect [[1],[2,3],[]] first
collect [3,1] first
my out = collect [0,1,2]: \a i ->
    my prev = if i == 0: 0 else: a[i-1].id
    a+[obs {id:prev+3,values:[i]}]
out[2].id"#;
    assert_eq!(
        run(src),
        ["(8, [3])", "(2, [0])", "[[1], [1], [1]]", "[3, 3]", "9"]
    );
}

#[test]
fn a_fold_keeps_the_declared_projection_order_and_single_evaluation_of_bounds() {
    let src = r#"struct duo 'a {left:'a,right:'a} with:
    impl Fold:
        type item = 'a
        our p.fold z f = f (f (f z p.right) p.left) p.right
my collect xs f = xs.fold [] f
my test group =
    my $count = 0
    my draw x =
        &count = $count+1
        x
    my add a i = a+[(i,group)]
    my xs = collect ((draw 2)..<(draw 4)) add
    my ys = collect (duo {left:5,right:8}) add
    ($count,xs,ys)
test [7]"#;
    assert_eq!(
        run(src),
        ["(2, [(2, [7]), (3, [7])], [(8, [7]), (5, [7]), (8, [7])])"]
    );
}

#[test]
fn readback_uses_the_callback_environment_at_each_instantiation() {
    let src = r#"struct obs {id:int,values:list int}
my go xs f = xs.fold [] f
my h seed = go [1,2] (\a i -> if i==1: a+[seed] else: a+[a[0]])
my rep seed a i =
    if i==1: a+[seed]
    else: a+[a[0]]
my partial = \x a i -> if i==1: a+[x] else: a+[a[0]]
my via seed = go [1,2] (rep seed)
h [2,3]
h 8
(h (obs {id:2,values:[3]}))[1].id
via [2,3]
(via (obs {id:2,values:[3]}))[1].values
go [1,2] (partial [[1]])"#;
    assert_eq!(
        run(src),
        [
            "[[2, 3], [2, 3]]",
            "[8, 8]",
            "2",
            "[[2, 3], [2, 3]]",
            "[3]",
            "[[[1]], [[1]]]"
        ]
    );
}

#[test]
fn a_generalized_empty_reopens_the_layout_demanded_by_each_reader() {
    let src = r"my empty=[]
my copy rows=rows.map (\row->[..row])
(copy empty,copy [[]],empty.map (\r->(r.0.x,r.0.y,r.1)), empty.map (\r->r[0].y))";
    assert_eq!(run(src), ["([], [[]], [], [])"]);
    let both = r"my copy r=(r.map (\p->p.x), r[0].y)
([].map copy, [[{x:4,y:7}]].map copy)";
    assert_eq!(run(both), ["([], [([4], 7)])"]);
    let lib = Prelude::standard().unwrap();
    for expr in ["r.x", "r.0", "r[0]", "[..r]"] {
        let code = format!("my xs:list int=[]\nxs.map (\\r->{expr})");
        assert!(lib.compile_script(code.as_str().into()).is_err(), "{code}");
    }
}

#[test]
fn a_row_copy_accepts_both_containers_but_still_checks_the_target_elements() {
    let src = r"my clone_rows (xs:list _) =
    my a:array (array float) = [..xs.map: \row -> [..row]]
    a
my x:array (array float)=[[1.0]]
my y:list (list float)=[[2.0]]
(clone_rows [], clone_rows [[]], clone_rows x, clone_rows y)";
    assert_eq!(run(src), ["([], [[]], [[1.0]], [[2.0]])"]);
    let lib = Prelude::standard().unwrap();
    for bad in [
        src.replace("list (list float)=[[2.0]]", "list (list bool)=[[true]]"),
        src.replace("array (array float)=[[1.0]]", "array (array bool)=[[true]]"),
        src.replace("clone_rows x", "clone_rows [1.0]"),
    ] {
        assert!(lib.compile_script(bad.as_str().into()).is_err(), "{bad}");
    }
}

#[test]
fn a_row_with_an_empty_child_still_runs_the_outer_step() {
    let src = r"my read r =
    say 1
    r.map (\x->x.y)
my xs=[]
(xs.map read,[[]].map read,[[{y:4,z:3}]].map read)";
    let mut log = Vec::new();
    assert_eq!(
        compile(src).run(&mut log, 128).unwrap(),
        ["([], [[]], [[4]])"]
    );
    assert_eq!(log, b"1\n1\n");
    let typed = r"my copy (r:list (opt (int,int)))=[..r]
([].map copy, [[]].map copy)";
    assert_eq!(run(typed), ["([], [[]])"]);
    let src = r"my f xs=xs.map (\r->r.map (\x->(x.0,x.1)))
(f [], f [[]], f [[(2,3)]])";
    assert_eq!(run(src), ["([], [[]], [[(2, 3)]])"]);
}

#[test]
fn empty_folds_follow_projected_elements_without_reading_one() {
    let src = r#"my build values n =
    (0..<n).fold [] (\a i -> if i == 0: a+[values[0]] else: a+[a[0]])
build [[2],[3]] 2
build [(true,[1])] 2
my no_rows:list (list int) = []
build no_rows 0
my project xs = xs.fold []: \a (x,i) ->
    if i == 0: a+[x]
    else: a+[a[0]]
project [([5],0),([2],1)]"#;
    assert_eq!(
        run(src),
        [
            "[[2], [2]]",
            "[(true, [1]), (true, [1])]",
            "[]",
            "[[5], [5]]"
        ]
    );
}

#[test]
fn fold_callbacks_use_each_actual_capture_and_keep_shadowed_inputs_open() {
    let src = r#"struct obs {i:int,values:list int}
my collect xs f = xs.fold []: \acc x -> acc+[f x]
my by_index data ids = collect ids: \i -> data[i]
my shadow data xs = collect xs: \data -> data
my rows = [obs {i:0,values:[1,2]},obs {i:1,values:[]}]
by_index [10,20] [1,0]
by_index [[10],[20,30]] [0,1,1]
my result = by_index rows [1,0]
result[1].values
by_index rows []
shadow 4 [[[1]],[]]
shadow [[2]] [1,2]
by_index [30,40] [0]"#;
    assert_eq!(
        run(src),
        [
            "[20, 10]",
            "[[10], [20, 30], [20, 30]]",
            "[1, 2]",
            "[]",
            "[[[1]], []]",
            "[1, 2]",
            "[30]",
        ]
    );
}

#[test]
fn the_second_map_callback_can_exit_the_enclosing_loop() {
    for call in ["xs.map", "std::data::list::map xs"] {
        let src = format!(
            r#"my xs = [1,2,3]
my $count = 0
for i in 0..<2:
    my a = {call}: \x ->
        &count += 1
        if x == 2: last
        x
    &count += builtin::length a
$count"#
        );
        assert_eq!(run(&src), ["()", "2"]);
    }
}

#[test]
fn mapped_resumptions_keep_their_prefix_and_each_distinct_suffix() {
    let src = r#"use std::control::nondet::*
nondet::list: [1,2].map: \x -> if nondet::branch(): [x] else: [-x]"#;
    assert_eq!(
        run(src),
        ["[[[1], [2]], [[1], [-2]], [[-1], [2]], [[-1], [-2]]]"]
    );
}

#[test]
fn fold_map_and_unannotated_folds_can_exchange_nested_products() {
    let src = r#"struct measurement {index:int, values:list int}
my visit n =
    my $count = 0
    my draw i =
        &count += 1
        measurement {index:i,values:[i,$count]}
    my xs = (0..<n).map draw
    my add (s,copy) row = (s+row.index,copy+[row])
    my (total,rows) = xs.fold (0,[]) add
    ($count,total,rows.map: \row -> row.values)
visit 0
visit 3
my build n = (0..<n).fold []: \a i ->
    a+[(i,(0..<i).map: \j -> measurement {index:j,values:[i,j]})]
my table = build 4
(table[3].1[2].values,builtin::length table[0].1)"#;
    assert_eq!(
        run(src),
        [
            "(0, 0, [])",
            "(3, 3, [[0, 1], [1, 2], [2, 3]])",
            "([3, 2], 0)",
        ]
    );
}

#[test]
fn linked_cells_keep_the_fold_layout_through_aliases_and_empty_visits() {
    let src = r#"struct obs {id:int,values:list int}
my push acc i = acc+[obs {id:i,values:[i,i+1]}]
my $count = 0
my &seen = &count
my $xs = []
my &buf = &xs
my before = $xs
&buf = (0..<0).fold $buf push
builtin::length $xs
&buf = (0..<3).fold $buf: \acc i ->
    &seen += 1
    push acc i
&xs = (3..<4).fold $xs push
($count,builtin::length before,$buf[1].values,$xs[3].id)"#;
    assert_eq!(run(src), ["()", "0", "()", "()", "(3, 0, [1, 2], 3)"]);
}

#[test]
fn independent_linked_cells_and_shadowed_names_keep_their_own_columns() {
    let src = r#"struct obs {id:int,values:list int}
my push acc i = acc+[obs {id:i,values:[i,i+1]}]
my initial = []
my $xs = initial
my $ys = []
my rows = (0..<3).fold [] push
&xs = rows
&ys += [(1,$xs[1].values)]
my old = $xs
my $xs = []
&xs = $xs + [(true,[[3],[]])]
(old[2].values,$ys,$xs)"#;
    assert_eq!(
        run(src),
        [
            "()",
            "()",
            "()",
            "([2, 3], [(1, [1, 2])], [(true, [[3], []])])"
        ]
    );
}

#[test]
fn linked_cells_have_a_layout_before_later_captures_are_ready() {
    let src = r#"struct obs {id:int,values:list int}
my push acc i = acc+[obs {id:i,values:[i,i+1]}]
my $xs = []
&xs = (0..<3).fold $xs push
my $counter = 0
my next () =
    &counter += 1
    $counter
next ()
($xs[1].values,$counter)"#;
    assert_eq!(run(src), ["()", "1", "([1, 2], 1)"]);
}

#[test]
fn a_linked_cell_can_grow_nested_rows_in_a_for_loop() {
    let src = r#"my $xs = []
for i in 0..<3:
    &xs += [(i,[i])]
$xs"#;
    assert_eq!(run(src), ["()", "[(0, [0]), (1, [1]), (2, [2])]"]);
}

#[test]
fn later_writes_cannot_change_the_invariant_type_of_a_linked_cell() {
    use yu_core::effect::nominal::syntax::Cause;
    let lib = Prelude::standard().unwrap();
    let src = r#"struct obs {id:int,values:list int}
my push acc i = acc+[obs {id:i,values:[i,i+1]}]
my $xs = []
my &buf = &xs
&xs = (0..<3).fold $xs push
&buf = [[]]"#;
    let err = lib.compile_script(src.into()).err().unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
    assert_eq!(&src[err.range], "&buf = [[]]");
    for bad in [
        "my $xs:list int = []\n&xs = (0..<3).fold $xs (\\a i -> a+[(i,i)])",
        "my $xs=[]\nmy &buf = &xs\n&buf = [(1,2)]\n&xs += [(3,4,5)]",
        "my a:list (int,list int) = [(1,[1])]\nmy b:list (int,list bool) = [(1,[true])]\nmy $xs = []\n&xs = a\n&xs = b",
        "struct a {id:int}\nstruct b {id:int}\nmy $xs=[]\n&xs=[a {id:1}]\n&xs=[b {id:2}]",
    ] {
        assert!(lib.compile_script(bad.into()).is_err(), "{bad}");
    }
}

#[test]
fn a_partly_known_row_keeps_the_actual_type_of_the_captured_field() {
    let src = r#"my store x =
    my $xs = []
    &xs = (0..<2).fold $xs: \a i -> a+[(i,x)]
    $xs
store 7
store [true]
store (2,3)
store [[5]]"#;
    assert_eq!(
        run(src),
        [
            "[(0, 7), (1, 7)]",
            "[(0, [true]), (1, [true])]",
            "[(0, (2, 3)), (1, (2, 3))]",
            "[(0, [[5]]), (1, [[5]])]"
        ]
    );
}

#[test]
fn cell_names_stay_local_across_module_boundaries() {
    let src = r#"my $xs = []
mod a:
    my $xs = []
    pub seen =
        &xs += [[2]]
        $xs
&xs += [(1,3)]
(a::seen,$xs)"#;
    assert_eq!(run(src), ["()", "([[2]], [(1, 3)])"]);
}
