//! §4.7b and §6.5. An element read contributes a lower bound.
//! A sequence kept in a sibling field retains its invariant interval.
use super::*;

#[test]
fn indexed_branch_arms_keep_both_supplied_tuple_widths_before_a_call() {
    let lib = Prelude::standard().unwrap();
    for expr in [
        "if b: x[0] else: y[0]",
        "case b: true -> x[0], false -> y[0]",
        "case just x[0]: just v -> v, nil -> y[0]",
        "case [just x[0],just y[0]]: [just v,..] -> v, _ -> x[0]",
    ] {
        let source = format!("pub f(b:bool)(x:list (int,int))(y:list (int,int,int))={expr}\n0");
        let (_, types) = lib.inspect_script(source.clone().into()).unwrap();
        assert_eq!(types, [("f".into(), Some("bool -> list (int, int) -> list (int, int, int) -> ((int, int) | (int, int, int))".into()))], "{source}");
    }
}

#[test]
fn a_pattern_on_an_indexed_option_joins_the_payloads_once() {
    let lib = Prelude::standard().unwrap();
    for (source, ty, call, value) in [
        (
            "pub f(x:(int,int))(y:(int,str))=case [just x,just y][0]: just v -> v, nil -> x",
            "(int, int) -> (int, str) -> (int, int | str)",
            "f (1,2) (3,\"s\")",
            "(1, 2)",
        ),
        (
            "pub f(x:(int,int))(y:{n:int})=case [just x,just y]: [just v,..] -> v, _ -> x",
            "(int, int) -> {n: int} -> ((int, int) | {n: int})",
            "f (1,2) {n:3,}",
            "(1, 2)",
        ),
    ] {
        let (_, types) = lib.inspect_script(format!("{source}\n0").into()).unwrap();
        assert_eq!(types, [("f".into(), Some(ty.into()))], "{source}");
        assert_eq!(run(&format!("{source}\n{call}")).0, [value]);
    }
}

#[test]
fn a_divergent_sibling_cannot_hide_an_established_list_interval() {
    let lib = Prelude::standard().unwrap();
    for (left, right) in [("int", "float"), ("(int,int)", "(int,int,int)")] {
        for expr in [
            "[{n:x,a:(1,2)},{n:y,a:3}]",
            "[{n:x,},{n:x,a:(1,2)},{n:y,a:3}]",
            "[just (x,(1,2))]+[just (y,3)]",
            "if b: [just {n:x,a:3}] else: [just {n:y,a:(1,2)}]",
            "case b: true -> (x,just 3), false -> (y,(1,2))",
            "if b: (x,just (1,2)) else: (y,3)",
        ] {
            let src = format!("pub f(b:bool)(x:list {left})(y:list {right})={expr}\n0");
            let err = lib.compile_script(src.clone().into()).err().expect(&src);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
}

#[test]
fn later_rows_can_supply_different_shapes_for_an_omitted_field() {
    let lib = Prelude::standard().unwrap();
    for (items, output) in [
        (
            "[{n:x,},{n:x,a:(1,2)},{n:y,a:3}]",
            "[(1, 0), (1, (1, 2)), (2, 3)]",
        ),
        (
            "[{n:y,a:3}]+[{n:x,}]+[{n:x,a:(1,2)}]",
            "[(2, 3), (1, 0), (1, (1, 2))]",
        ),
    ] {
        let src = format!(
            "my get r=case r: {{n,a=0}} -> (n[0],a)
pub f(x:list int)(y:list int)=
    my rows={items}
    rows.map get
f [1] [2]"
        );
        let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
        assert_eq!(
            types,
            [(
                "f".into(),
                Some("list int -> list int -> list (int, (int | (int, int)))".into())
            )],
            "{src}"
        );
        assert_eq!(script.run(&mut vec![], 128).unwrap(), [output], "{src}");
    }
}

#[test]
fn selected_rows_keep_the_common_fields_and_only_run_the_chosen_arm() {
    for expr in [
        "if b: left() else: right()",
        "case b: true -> left(), false -> right()",
    ] {
        let source = format!(
            r#"my get r=case r: {{n,a=0}} -> (n[0],a)
my f(b:bool)(x:list int)(y:list int)=
    my left()={{say "L"; [{{n:x,}},{{n:x,a:(1,2)}}]}}
    my right()={{say "R"; [{{n:y,a:3}}]}}
    my rows={expr}
    (rows[0].n[0],rows.map (\r -> r.n[0]),rows.map get)
f true [1] [2]
f false [1] [2]"#
        );
        let (values, printed) = run(&source);
        assert_eq!(printed, "L\nR\n", "{source}");
        assert_eq!(
            values,
            ["(1, [1, 1], [(1, 0), (1, (1, 2))])", "(2, [2], [(2, 3)])"],
            "{source}"
        );
    }
}

#[test]
fn open_constructors_in_corresponding_fields_join_their_payloads() {
    let lib = Prelude::standard().unwrap();
    for (expr, ty, output) in [
        (
            "if b: (1,[(1,2)]) else: (2,[3])",
            "(int, array (int | (int, int)))",
            "((1, [(1, 2)]), (2, [3]))",
        ),
        (
            "case b: true -> (1,just (1,2)), false -> (2,just (3,4,5))",
            "(int, opt ((int, int) | (int, int, int)))",
            "((1, opt::just (1, 2)), (2, opt::just (3, 4, 5)))",
        ),
        (
            "[{n:1,v:just (2,[(1,2)])}]+[{n:2,v:just (3,[4])}]",
            "list {n: int, v: opt (int, array (int | (int, int)))}",
            "([{n: 1, v: opt::just (2, [(1, 2)])}, {n: 2, v: opt::just (3, [4])}], [{n: 1, v: opt::just (2, [(1, 2)])}, {n: 2, v: opt::just (3, [4])}])",
        ),
    ] {
        let source = format!("pub f(b:bool)={expr}");
        let (_, types) = lib.inspect_script(format!("{source}\n0").into()).unwrap();
        assert_eq!(
            types,
            [("f".into(), Some(format!("bool -> {ty}")))],
            "{source}"
        );
        assert_eq!(
            run(&format!("{source}\n(f true,f false)")).0,
            [output],
            "{source}"
        );
    }
}

#[test]
fn joining_open_payloads_retains_both_widths_and_adjacent_list_bounds() {
    let lib = Prelude::standard().unwrap();
    for source in [
        "pub f(b:bool)=\n    my r=if b: (1,[(1,2)]) else: (2,[(3,4,5)])\n    r.1[0].0\n0",
        "pub f(x:list int)(y:list float)=[(x,just (1,2)),(y,just 3)]\n0",
        "pub f(x:list (int,int))(y:list (int,int,int))=[just (x,[(1,2)])]+[just (y,[3])]\n0",
    ] {
        let error = lib.compile_script(source.into()).err().expect(source);
        assert_eq!(error.cause, Cause::InconsistentTypes, "{source}");
    }
}

#[test]
fn a_case_can_forward_a_payload_read_through_a_selected_row() {
    let lib = Prelude::standard().unwrap();
    for (field, ty, result) in [
        (
            "(1,2)",
            "((int, int) | (int, int, int))",
            "((1, 2), (3, 4, 5))",
        ),
        (
            "{a:1,}",
            "({a: int} | (int, int, int))",
            "({a: 1}, (3, 4, 5))",
        ),
        ("[1]", "(array int | (int, int, int))", "([1], (3, 4, 5))"),
    ] {
        let source = format!(
            "pub f(b:bool)=\n    my rows=if b: [(1,just {field})] else: [(2,nil)]\n    case rows[0].1: just v -> v, nil -> (3,4,5)"
        );
        let (_, types) = lib.inspect_script(format!("{source}\n0").into()).unwrap();
        assert_eq!(
            types,
            [("f".into(), Some(format!("bool -> {ty}")))],
            "{source}"
        );
        assert_eq!(
            run(&format!("{source}\n(f true,f false)")).0,
            [result],
            "{source}"
        );
    }
}

#[test]
fn a_fresh_array_of_case_results_keeps_each_alternative_for_its_readers() {
    let lib = Prelude::standard().unwrap();
    let prefix = "pub f(b:bool)=
    my rows=case b: true -> [{z:just (1,2),}], false -> [{z:nil,}]
    my v=case rows[0].z: just t -> t, nil -> (3,4,5)
    ";
    let src = format!("{prefix}[v].map (\\r -> r)");
    let (_, types) = lib.inspect_script(format!("{src}\n0").into()).unwrap();
    assert_eq!(
        types,
        [(
            "f".into(),
            Some("bool -> list ((int, int) | (int, int, int))".into())
        )]
    );
    assert_eq!(
        run(&format!("{src}\n(f true,f false)")).0,
        ["([(1, 2)], [(3, 4, 5)])"]
    );
    for use_site in [
        "v.0",
        "[v][0].0",
        "[v].map (\\r -> r.0)",
        "my xs:list (int,int)=[v]\n    xs",
        "my $xs:list (int,int)=[(1,2)]\n    &xs[0]=v\n    $xs",
    ] {
        let src = format!("{prefix}{use_site}\n0");
        let err = lib.compile_script(src.clone().into()).err().expect(&src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn an_option_field_preserves_the_sequence_witness_at_a_position() {
    let lib = Prelude::standard().unwrap();
    let source = r#"pub f(b:bool)=
    my v=case (if b: (1,just [1]) else: (2,nil)).1: just x -> x, nil -> (3,4)
    [v].map (\t -> t.0)
0"#;
    let err = lib.compile_script(source.into()).err().expect(source);
    assert_eq!(err.cause, Cause::InconsistentTypes);
    assert_eq!(&source[err.range], ".0");
}

#[test]
fn keeping_the_selected_list_and_reading_an_element_have_different_bounds() {
    let lib = Prelude::standard().unwrap();
    for selected in [
        "v",
        "[v,x][0]",
        "[[v]][0][0]",
        r"([v,x].map (\a -> a))[0]",
        r"[v,x].fold x (\a t -> t)",
    ] {
        let prefix = format!(
            "pub f(b:bool)(x:list (int,int))(y:list (int,int,int))=
    my v=case (if b: just x else: nil): just a -> a, nil -> x
    my z={selected}
    "
        );
        for whole in [
            "[just z,just y]",
            "[just z]+[just y]",
            "if b: [just z] else: [just y]",
            "case b: true -> just z, false -> just y",
        ] {
            let src = format!("{prefix}{whole}\n0");
            let err = lib.compile_script(src.clone().into()).err().expect(&src);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
        let src = format!("{prefix}[z[0],y[0]]");
        let (_, types) = lib.inspect_script(format!("{src}\n0").into()).unwrap();
        let expected = "bool -> list (int, int) -> list (int, int, int) -> array ((int, int) | (int, int, int))";
        assert_eq!(types, [("f".into(), Some(expected.into()))], "{src}");
        assert_eq!(
            run(&format!(
                "{src}\n(f true [(1,2)] [(3,4,5)],f false [(6,7)] [(8,9,10)])"
            ))
            .0,
            ["([(1, 2), (3, 4, 5)], [(6, 7), (8, 9, 10)])"],
            "{src}"
        );
    }
}

#[test]
fn the_selected_list_retains_its_field_types_under_just() {
    let lib = Prelude::standard().unwrap();
    let selected = |ty: &str| {
        format!(
            "pub f(b:bool)(x:list (int,int))(y:list {ty})=
    my v=case (if b: (1,just x) else: (1,nil)).1: just a -> a, nil -> x
    [just v,just y]"
        )
    };
    let invalid = format!("{}\n0", selected("(int,str)"));
    let err = lib
        .compile_script(invalid.clone().into())
        .err()
        .expect(&invalid);
    assert_eq!(err.cause, Cause::InconsistentTypes);
    let src = selected("(int,int)");
    let (_, types) = lib.inspect_script(format!("{src}\n0").into()).unwrap();
    assert_eq!(
        types,
        [(
            "f".into(),
            Some(
                "bool -> list (int, int) -> list (int, int) -> array (opt list (int, int))".into()
            )
        )],
    );
    assert_eq!(
        run(&format!("{src}\nf false [(1,2)] [(3,4)]")).0,
        ["[opt::just [(1, 2)], opt::just [(3, 4)]]"]
    );
}

#[test]
fn selected_options_keep_their_payload_through_nested_products_and_new_arrays() {
    let lib = Prelude::standard().unwrap();
    let prefix = "pub f(b:bool)=
    my v=case (if b: ((1,just (1,2)),2) else: ((1,nil),2)).0.1: just a -> a, nil -> (3,4,5)
    ";
    for (use_site, ty, result) in [
        (
            "[v]+[(1,2)]",
            "list ((int, int) | (int, int, int))",
            "([(1, 2), (1, 2)], [(3, 4, 5), (1, 2)])",
        ),
        (
            "[just v]",
            "array (opt ((int, int) | (int, int, int)))",
            "([opt::just (1, 2)], [opt::just (3, 4, 5)])",
        ),
    ] {
        let src = format!("{prefix}{use_site}");
        let (_, types) = lib.inspect_script(format!("{src}\n0").into()).unwrap();
        assert_eq!(
            types,
            [("f".into(), Some(format!("bool -> {ty}")))],
            "{src}"
        );
        assert_eq!(
            run(&format!("{src}\n(f true,f false)")).0,
            [result],
            "{src}"
        );
    }
}

#[test]
fn reopening_an_append_keeps_the_parameter_and_each_constructed_row() {
    let lib = Prelude::standard().unwrap();
    let add = "pub add xs x=xs+[{k:x,m:1}]";
    let src = format!("{add}\nmy a:list {{k:int,m:int}}=[{{k:3,m:2}}]\nadd a 5");
    let (_, types) = lib.inspect_script(src.clone().into()).unwrap();
    let ty = "list ('a | {k: 'b, m: int}) -> 'b -> list ('a | {k: 'b, m: int})";
    assert_eq!(types, [("add".into(), Some(ty.into()))]);
    assert_eq!(run(&src).0, ["[{k: 3, m: 2}, {k: 5, m: 1}]"]);

    let fixed = format!("{add}\nmy a:list int=[1]\nadd a 5");
    assert_eq!(
        compile(&fixed).err().expect(&fixed).cause,
        Cause::InconsistentTypes
    );

    // SequenceScheme.append_iff also applies when the result is unused.
    let dropped = r#"pub add xs x=
    my ignored=xs+[{k:x,m:1}]
    7
my a:list {k:int,m:int}=[{k:3,m:2}]
add a "bad""#;
    assert_eq!(
        compile(dropped).err().expect(dropped).cause,
        Cause::Branch(yu_core::recursive::branch::Error::Inconsistent)
    );
}

#[test]
fn an_open_record_append_cannot_change_an_established_field_arity() {
    let f = "pub f(b:bool) xs=xs+[if b: ({a:(1,2),n:1}) else: ({a:(3,4,5),n:7})]";
    for head in ["list", "array"] {
        let bad = format!("{f}\nmy a:{head} {{a:(int,int),n:int}}=[{{a:(1,2),n:2}}]\nf false a");
        assert_eq!(
            compile(&bad).err().expect(&bad).cause,
            Cause::Branch(yu_core::recursive::branch::Error::Inconsistent),
            "{bad}"
        );
    }
    let fresh = format!(
        r"{f}
my z=f false [{{a:(8,9),n:4}}]
z.map (\r -> r.n+1)"
    );
    assert_eq!(run(&fresh).0, ["[5, 8]"]);
}
