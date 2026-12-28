//! §3c.1, §4b.1. A single accumulator can hold disjoint item layouts.
//! Check observable values, order, saved prefixes and the static bounds.
use super::*;

#[test]
fn a_map_reads_its_input_once_even_when_the_callback_replaces_it() {
    let src = r#"my $p:list any=[..(1..2),(3,4),false]
my $n = 0
my ys = $p.map: \x -> {&n = $n+1; &p=[]; x}
($n,$p,ys)
ys.map: \x -> [x]"#;
    assert_eq!(
        run(src).0,
        [
            "(4, [], [1, 2, (3, 4), false])",
            "[[1], [2], [(3, 4)], [false]]"
        ]
    );
}

#[test]
fn optional_rows_keep_the_flag_when_copied_filtered_and_defaulted() {
    let src = r#"my $xs:array {x?:any} = [{x:1,}, {}, {x:(2,3),}]
my ys = $xs.map: \r -> r
&xs[0]={}
(ys,$xs)
ys.map: \r -> case r: {x=0} -> x
ys.fold []: \a r -> case r: {x} -> a+[x], _ -> a"#;
    assert_eq!(
        run(src).0,
        [
            "()",
            "([{x: 1}, {}, {x: (2, 3)}], [{}, {}, {x: (2, 3)}])",
            "[1, 0, (2, 3)]",
            "[1, (2, 3)]"
        ]
    );
}

#[test]
fn named_inline_and_wrapped_callbacks_agree_on_nested_results() {
    let src = r#"my pair x=(x,7)
my wrap xs=xs.map: \x -> (x,7)
my $xs:list any = [1,(2,3),false]
wrap $xs
$xs.map pair
$xs.map: \x -> {v:[x],}
$xs.map: \x -> (x,7)"#;
    let pairs = "[(1, 7), ((2, 3), 7), (false, 7)]";
    assert_eq!(
        run(src).0,
        [
            pairs,
            pairs,
            "[{v: [1]}, {v: [(2, 3)]}, {v: [false]}]",
            pairs
        ]
    );
}

#[test]
fn only_an_uncut_prefix_can_be_extended_in_place() {
    let src = r#"my $xs:list any = [1,(2,3),false]
my $history:list (list any) = []
my ys = $xs.fold []: \a v -> {&history = $history+[a]; a+[v,v]}
($history,ys)
$xs.fold []: \a v -> [v]+a
$xs.fold []: \a v -> case a: [] -> [v], [_,..tail] -> tail+[v]"#;
    assert_eq!(
        run(src).0,
        [
            "([[], [1, 1], [1, 1, (2, 3), (2, 3)]], [1, 1, (2, 3), (2, 3), false, false])",
            "[false, (2, 3), 1]",
            "[false]"
        ]
    );
}

#[test]
fn empty_seeds_have_no_phantom_item_or_callback() {
    let src = r#"my $p:list any=[]
my old = $p
$p.map: \x -> {say 1; x}
&p=[7,false]
(old,$p)"#;
    let (roots, out) = run(src);
    assert!(out.is_empty());
    assert_eq!(roots, ["[]", "()", "([], [7, false])"]);
    let rows = r#"my $p:list {x?:any}=[]
my old = $p
$p.fold []: \acc r -> acc+[r]
&p=[{}, {x:[2,3],}]
(old,$p)"#;
    assert_eq!(run(rows).0, ["[]", "()", "([], [{}, {x: [2, 3]}])"]);
}

#[test]
fn fresh_list_results_accept_an_any_demand_across_call_boundaries() {
    let mapped = r#"my id x = x
my ys:list (list int) = [[1,2],[3]]
my build() = ys.map id
my xs:list any = build()
xs"#;
    assert_eq!(run(mapped).0, ["[[1, 2], [3]]"]);

    let folded = r#"my ys:list {x?:int} = [{}, {x:3,}, {}]
my xs:list any = ys.fold []: \a x -> a+[x]
xs"#;
    assert_eq!(run(folded).0, ["[{}, {x: 3}, {}]"]);

    let mixed = r#"my id x = x
my build() = [{k:1,},{k:(1,true),}].map id
my $xs = build()
my before:list any = $xs
&xs[0] = false
(before,$xs)"#;
    assert_eq!(
        run(mixed).0,
        ["()", "([{k: 1}, {k: (1, true)}], [false, {k: (1, true)}])"]
    );
}

#[test]
fn forwarding_an_established_element_keeps_the_same_invariant_bound() {
    for body in [
        "my build():list (list int) = [[1]]",
        "my build():array (list int) = [[1]]",
        "my build():list (list int) = [[1]].map id",
        "my ys:list (list int) = [[1]]\nmy build() = [[2]]+ys",
        "my ys:list {x:int} = [{x:1,}]\nmy pass (a:list {x:int}) = a\nmy build() = pass ys",
    ] {
        for read in [
            "my z:list any = build()\nz",
            "my $z = build()\nmy q:list any = $z\n$z",
        ] {
            let src = format!("my id x = x\n{body}\n{read}");
            assert!(compile(&src).is_err(), "{src}");
        }
    }
}

#[test]
fn a_mapped_any_stays_opaque_beside_a_fixed_writable_sibling() {
    let src = r#"my $p:list any=[1,(2,3)]
my $ys = $p.map: \r -> (r,7)
&ys[0]=(false,8)
$ys[0].1+1"#;
    assert_eq!(run(src).0, ["()", "9"]);
    let via_wrapper = r#"my $p:list any=[1,2]
my wrap xs=xs.map: \x -> (x,7)
my $ys = wrap $p
&ys[0]=((8,9),6)
$ys"#;
    assert_eq!(run(via_wrapper).0, ["()", "[((8, 9), 6), (2, 7)]"]);
    for bad in [
        r#"my $p:list any=[1,(2,3)]
my $ys = $p.map: \r -> (r,7)
&ys[0]=(true,false)"#,
        r#"my $p:list any=[1,(2,3)]
my $ys = $p.map: \r -> (r,7)
$ys[0].0+1"#,
        r#"my $p:list any=[1,2]
my wrap xs=xs.map: \x -> (x,7)
my $ys = wrap $p
&ys[0]=(true,false)"#,
    ] {
        let issue = compile(bad).err().expect(bad);
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{bad}");
    }
    let nested = r#"my $p:list any=[1,2]
my ys = $p.map: \v -> [v]
ys[0][0]+1"#;
    assert_eq!(
        compile(nested).err().expect(nested).cause,
        Cause::Branch(yu_core::recursive::branch::Error::Inconsistent)
    );
}

#[test]
fn different_tuple_widths_preserve_order_and_callback_counts() {
    let source = r#"my f(b:bool)=
    my xs=(if b: [(1,2)] else: [(1,2),(6,7)])+[(3,4,5)]
    my $n=0
    my ys=xs.map (\v -> {&n=$n+1; v})
    my zs=ys.fold [] (\r v -> r+[v])
    ($n,zs,case zs: [x,..rest] -> rest+[x], _ -> [])
f true
f false"#;
    assert_eq!(
        run(source).0,
        [
            "(2, [(1, 2), (3, 4, 5)], [(3, 4, 5), (1, 2)])",
            "(3, [(1, 2), (6, 7), (3, 4, 5)], [(6, 7), (3, 4, 5), (1, 2)])",
        ]
    );
}

#[test]
fn empty_runs_do_not_invent_a_first_row() {
    let source = r#"my f(b:bool)=
    my xs=(if b: [] else: [(1,2)])+(if b: [] else: [(3,4,5)])
    my $n=0
    my ys=xs.map (\v -> {&n=$n+1; v})
    ($n,ys,ys.map (\x -> [x]))
f true
f false"#;
    assert_eq!(
        run(source).0,
        [
            "(0, [], [])",
            "(2, [(1, 2), (3, 4, 5)], [[(1, 2)], [(3, 4, 5)]])"
        ]
    );
}

const MIXED_ROWS: &str = r#"my f(b:bool)=
    my xs=(if b: [((1,true),3)] else: [((1,true),3),((2,true),8)])+[(false,4)]
"#;

#[test]
fn tags_stay_on_the_mixed_component_across_folds_and_patterns() {
    let source = format!(
        r#"{MIXED_ROWS}    my ys=xs.map (\v -> v)
    my zs=ys.fold [] (\r v -> r+[v])
    (ys[0].1,zs.map (\v -> v.1),case zs: [(q,n),..] -> n+1, _ -> 0)
(f true,f false)"#
    );
    assert_eq!(run(&source).0, ["((3, [3, 4], 4), (3, [3, 8, 4], 4))"]);
    for bad in [
        source.replace("ys[0].1", "ys[0].0.0"),
        source.replace("n+1", "q.0"),
    ] {
        assert_eq!(
            compile(&bad).err().expect(&bad).cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn copying_mixed_rows_retains_a_fixed_writable_sibling() {
    let source = format!(
        r#"{MIXED_ROWS}    my ys=xs.map (\v -> v)
    my $copy=ys
    &copy[0]=(false,9)
    (ys[0].1,$copy[0].1)
(f true,f false)"#
    );
    assert_eq!(run(&source).0, ["((3, 9), (3, 9))"]);
    assert!(compile(&source.replace("false,9", r#"false,"bad""#)).is_err());
}

#[test]
fn reindexing_the_result_of_a_list_valued_map_keeps_the_row_layout() {
    let source = format!(
        r#"{MIXED_ROWS}    my ys=xs.map (\v -> [v])
    (ys[0][0].1,ys[1][0].1)
(f true,f false)"#
    );
    assert_eq!(run(&source).0, ["((3, 4), (3, 8))"]);
    assert!(compile(&source.replace("[0].1", "[0].0.0")).is_err());
}

#[test]
fn a_nested_spread_rebuilds_the_same_mixed_row() {
    let source = "my f()=
    my xs=[..[..[((1,true),3)]],(false,4)]
    case xs: [(q,n),..] -> n+1, _ -> 0
f()";
    assert_eq!(run(source).0, ["4"]);
    assert!(compile(&source.replace("n+1", "q.0")).is_err());
}

#[test]
fn a_mixed_write_is_a_lower_bound_across_statement_roots() {
    let src = "my xs=[((1,true),3),(false,4)]
my $a=xs
my old = $a
&a[0]=((2,true),9)
my n = $a[0].1
&a[0]=(false,5)
(old,n,$a)";
    assert_eq!(
        run(src).0,
        [
            "()",
            "()",
            "([((1, true), 3), (false, 4)], 9, [(false, 5), (false, 4)])"
        ]
    );
    assert!(compile(&src.replace("[0].1", "[0].0.0")).is_err());
}

#[test]
fn replacing_a_whole_tuple_can_change_arity_without_mutating_a_snapshot() {
    let src = "my xs=[(1,2)]+[(3,4,5)]
my $a=xs
my old = $a
&a[0]=(3,4,5)
(old,$a)";
    assert_eq!(
        run(src).0,
        ["()", "([(1, 2), (3, 4, 5)], [(3, 4, 5), (3, 4, 5)])"]
    );
}

#[test]
fn a_copied_finite_union_retains_its_lower_bounds_after_indexed_writes() {
    let lib = Prelude::standard().unwrap();
    for copy in ["xs", r"xs.map (\x->x)", r"xs.fold [] (\r v -> r+[v])"] {
        let prefix = format!(
            "pub f(b:bool)=
    my xs=(if b: [(1,2)] else: [])+[(3,4,5)]
    my $a={copy}
    my old = $a
    &a[0]=(3,4,5)
    "
        );
        let src = format!("{prefix}(old,$a)\n(f true,f false)");
        assert_eq!(
            run(&src).0,
            ["(([(1, 2), (3, 4, 5)], [(3, 4, 5), (3, 4, 5)]), ([(3, 4, 5)], [(3, 4, 5)]))"],
            "{src}"
        );
        let (_, types) = lib.inspect_script(src.into()).unwrap();
        let row = "list ((int, int) | (int, int, int))";
        assert_eq!(
            types,
            [("f".into(), Some(format!("bool -> ({row}, {row})")))],
            "{copy}"
        );
        for read in [
            "$a[0]+1",
            "$a[0].2",
            "my narrow:list (int,int,int) = $a\n    narrow",
        ] {
            let src = format!("{prefix}{read}\n(f true,f false)");
            let err = compile(&src).err().expect(&src);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
}

#[test]
fn fresh_map_and_fold_results_contribute_their_callback_tuple_widths() {
    let lib = Prelude::standard().unwrap();
    let header = "my pick a=a\npub f(b:bool)(x:list (int,int))(y:list (int,int,int))=";
    let call = "(f true [(1,2)] [(3,4,5)], f false [(1,2)] [(3,4,5)])";
    let ty =
        "bool -> list (int, int) -> list (int, int, int) -> list ((int, int) | (int, int, int))";
    let both = "([(1, 2), (3, 4, 5)], [(1, 2), (3, 4, 5)])";
    let branches = "([(1, 2)], [(3, 4, 5)])";
    for (rows, result) in [
        ("x.map pick + y.map pick", both),
        (r"x.fold [] (\r a->r+[a]) + y.map pick", both),
        (r"[1].map (\n->(n,2)) + [3].map (\n->(n,4,5))", both),
        ("if b: x.map pick else: y.map pick", branches),
        ("case b: true -> x.map pick, false -> y.map pick", branches),
    ] {
        let start = format!("{header}\n    my xs={rows}\n    ");
        let src = format!("{start}xs\n{call}");
        let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
        assert_eq!(types, [("f".into(), Some(ty.into()))], "{src}");
        assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), [result], "{src}");
        for read in ["xs[0].0", r"xs.map (\row -> row.1)"] {
            let src = format!("{start}{read}\n0");
            let err = lib.compile_script(src.clone().into()).err().expect(&src);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
    // An input list used directly still fixes its own element type.
    for rows in ["x.map pick + y", "x + y.map pick"] {
        let src = format!("{header}\n    {rows}\n0");
        let err = lib.compile_script(src.clone().into()).err().expect(&src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn a_late_list_method_contributes_before_patterns_and_writes_choose_a_width() {
    let lib = Prelude::standard().unwrap();
    let header = "my id t=t\npub f(i:int)(x:list (int,int))(y:list (int,int,int))=";
    let row = "list ((int, int) | (int, int, int))";
    let ty = format!("int -> list (int, int) -> list (int, int, int) -> ({row}, {row})");
    for rows in [
        "(x.map id).map id + y.map id",
        r"x.fold [] (\r a->r+[a]) + y.map id",
    ] {
        let start = format!("{header}\n    my $a={rows}\n    ");
        let write = format!("{start}my old = $a\n    &a[i]=(7,8)\n    ");
        let src = format!("{write}(old,$a)\nf 0 [(1,2)] [(3,4,5)]");
        let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
        assert_eq!(types, [("f".into(), Some(ty.clone()))], "{src}");
        assert_eq!(
            script.run(&mut Vec::new(), 128).unwrap(),
            ["([(1, 2), (3, 4, 5)], [(7, 8), (3, 4, 5)])"],
            "{src}"
        );
        for src in [
            format!("{header}\n    my xs={rows}\n    case xs: [(a,b),..] -> a, _ -> 0\n0"),
            format!("{write}old[i].0\n0"),
            format!("{write}($a)[i].0\n0"),
        ] {
            let err = lib.compile_script(src.clone().into()).err().expect(&src);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
}

#[test]
fn computed_tuple_fields_join_by_position_before_the_first_call() {
    let lib = Prelude::standard().unwrap();
    let header = "my id t=t\npub f(b:bool)(x:list (int,int))(y:list int)=";
    let call = "(f true [(1,2),(5,6)] [3,4], f false [(1,2),(5,6)] [3,4])";
    let row = "((int | (int, int)), (int | (int, int)))";
    let both = "([((1, 2), 3), (4, (5, 6))], [((1, 2), 3), (4, (5, 6))])";
    for (values, kind, expected) in [
        ("[(x[0],y[0]),(y[1],x[1])]", "array", both),
        ("[id ((1,2),3),id (4,(5,6))]", "array", both),
        ("[((1,2),id 3),(id 4,(5,6))]", "array", both),
        (
            r"[1].map (\n->((n,2),3)) + [4].map (\n->(n,(5,6)))",
            "list",
            both,
        ),
        (
            "if b: [(x[0],y[0])] else: [(y[1],x[1])]",
            "array",
            "([((1, 2), 3)], [(4, (5, 6))])",
        ),
    ] {
        let start = format!("{header}\n    my xs={values}\n    ");
        let src = format!("{start}xs\n{call}");
        let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
        let ty = format!("bool -> list (int, int) -> list int -> {kind} {row}");
        assert_eq!(types, [("f".into(), Some(ty))], "{src}");
        assert_eq!(
            script.run(&mut Vec::new(), 128).unwrap(),
            [expected],
            "{src}"
        );

        let src = format!("{start}xs[0].0.0\n0");
        let err = lib.compile_script(src.clone().into()).err().expect(&src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        assert_eq!(&src[err.range.clone()], ".0", "{src}");
        assert_eq!(err.range.start, src.rfind(".0").unwrap(), "{src}");
    }
}

#[test]
fn a_later_read_and_an_independent_literal_do_not_fix_each_others_widths() {
    let lib = Prelude::standard().unwrap();
    for rows in [
        "if b: [(1,2)] else: [(3,4,5)]",
        "if b: [id (1,2)] else: [id (3,4,5)]",
    ] {
        let src = format!(
            "my id t=t
pub f(b:bool)=
    my xs={rows}
    my tmp=[id (3,4),id 7]
    my res=if b: xs[0] else: (8,9)
    (res,tmp)
(f true,f false)"
        );
        let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
        let ty = "bool -> (((int, int) | (int, int, int)), array (int | (int, int)))";
        assert_eq!(types, [("f".into(), Some(ty.into()))], "{src}");
        assert_eq!(
            script.run(&mut Vec::new(), 128).unwrap(),
            ["(((1, 2), [(3, 4), 7]), ((8, 9), [(3, 4), 7]))"],
            "{src}"
        );
    }
}

#[test]
fn indexing_homogeneous_literals_supplies_each_computed_component() {
    let src = "pub f(b:bool)=
    my x=[(1,2),(5,6)]
    my y=[3,4]
    if b: [(x[0],y[0])] else: [(y[1],x[1])]
(f true,f false)";
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    let ty = "bool -> array ((int | (int, int)), (int | (int, int)))";
    assert_eq!(types, [("f".into(), Some(ty.into()))]);
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        ["([((1, 2), 3)], [(4, (5, 6))])"]
    );
}
