//! §4b.1, §6.5. SequenceUpdates.interval_iff includes intermediate
//! replacements even when a later write restores the initial value.
use super::*;

#[test]
fn a_transient_replacement_contributes_to_every_snapshot() {
    let lib = Prelude::standard().unwrap();
    for (body, output) in [
        ("my $xs = [x,0]\n    &xs[i] = y", "([[3], 0], [[1], 0])"),
        (
            "my $xs = [x]\n    &xs[i] = 0\n    &xs[i] = y",
            "([[3]], [[1]])",
        ),
    ] {
        let src = format!(
            "pub f(i:int)(x:list int)(y:list int)=
    {body}
    my during = $xs
    &xs[i] = x
    (during, $xs)"
        );
        let (_, types) = lib.inspect_script(format!("{src}\n0").into()).unwrap();
        let ty = "int -> list int -> list int -> (list (int | list int), list (int | list int))";
        assert_eq!(types, [("f".into(), Some(ty.into()))], "{src}");
        assert_eq!(run(&format!("{src}\nf 0 [1] [3]")).0, [output], "{src}");
    }
}

#[test]
fn a_wrapped_element_retains_each_supplied_alternative_once() {
    let lib = Prelude::standard().unwrap();
    for (initial, replace, ty, output) in [
        (
            "[(1,x),(1,0)]",
            "(1,id y)",
            "list (int, (int | list int))",
            "[(1, [1]), (1, [3])]",
        ),
        (
            "[{a:x,},{a:0,}]",
            "{a:y,}",
            "list {a: (int | list int)}",
            "[{a: [1]}, {a: [3]}]",
        ),
        (
            "[(just x,x),(just 0,0)]",
            "(just y,y)",
            "list (opt (int | list int), (int | list int))",
            "[(opt::just [1], [1]), (opt::just [3], [3])]",
        ),
        (
            "[just (just x),just (just 0)]",
            "just (just y)",
            "list (opt (opt (int | list int)))",
            "[opt::just(opt::just [1]), opt::just(opt::just [3])]",
        ),
        (
            "[[x],[0]]",
            "[[y][0]]",
            "list (array (int | list int))",
            "[[[1]], [[3]]]",
        ),
    ] {
        let src = format!(
            "my id z=z
pub f(i:int)(x:list int)(y:list int)=
    my $xs = {initial}
    &xs[i] = {replace}
    $xs"
        );
        let (_, types) = lib.inspect_script(format!("{src}\n0").into()).unwrap();
        assert_eq!(
            types,
            [(
                "f".into(),
                Some(format!("int -> list int -> list int -> {ty}"))
            )],
            "{src}"
        );
        assert_eq!(run(&format!("{src}\nf 1 [1] [3]")).0, [output], "{src}");
    }
}

#[test]
fn overwriting_a_conflicting_sequence_does_not_remove_its_interval() {
    let lib = Prelude::standard().unwrap();
    for (left, right) in [
        ("int", "float"),
        ("int", "str"),
        ("(int,int)", "(int,int,int)"),
    ] {
        for (initial, value, restore) in [
            ("[x,0]", "y", "x"),
            ("[0,x]", "id y", "0"),
            ("[(1,x),(1,0)]", "(1,y)", "(1,x)"),
            ("[{a:x,},{a:0,}]", "{a:y,}", "{a:x,}"),
            ("[just x,just 0]", "just y", "just x"),
            ("[[x],[0]]", "[[y][0]]", "[x]"),
        ] {
            let src = format!(
                "my id z=z
pub f(i:int)(x:list {left})(y:list {right})=
    my $xs = {initial}
    &xs[i] = {value}
    &xs[i] = {restore}
    $xs
0"
            );
            let err = lib.compile_script(src.clone().into()).err().expect(&src);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
}

#[test]
fn indirect_sources_retain_their_intervals_inside_each_field() {
    let lib = Prelude::standard().unwrap();
    for source in [
        "if b: x else: 0",
        "case b: true -> x, false -> 0",
        "[x,0][if b: 0 else: 1]",
        "(if b: (1,x) else: (2,0)).1",
        "case (if b: (1,just x) else: (1,nil)).1: just t -> t, nil -> 0",
    ] {
        for (expr, ty, output) in [
            ("[v]+[y]", "list (int | list int)", "([[1], [3]], [0, [3]])"),
            (
                "[(1,just v),(2,just y)]",
                "array (int, opt (int | list int))",
                "([(1, opt::just [1]), (2, opt::just [3])], [(1, opt::just 0), (2, opt::just [3])])",
            ),
        ] {
            let src = format!(
                "pub f(b:bool)(x:list int)(y:list int)=
    my v = {source}
    {expr}"
            );
            let (_, types) = lib.inspect_script(format!("{src}\n0").into()).unwrap();
            assert_eq!(
                types,
                [(
                    "f".into(),
                    Some(format!("bool -> list int -> list int -> {ty}"))
                )],
                "{src}"
            );
            assert_eq!(
                run(&format!("{src}\n(f true [1] [3], f false [1] [3])")).0,
                [output],
                "{src}"
            );
            let invalid = format!("{}\n0", src.replace("y:list int", "y:list float"));
            let error = lib
                .compile_script(invalid.clone().into())
                .err()
                .expect(&invalid);
            assert_eq!(error.cause, Cause::InconsistentTypes, "{invalid}");
        }
    }
}

#[test]
fn open_sequence_arms_share_a_center_after_selecting_an_option_field() {
    let lib = Prelude::standard().unwrap();
    let src = "pub f(b:bool)=
    my v = case (if b: (1,just [1]) else: (1,nil)).1: just a -> a, nil -> (3,4)
    [v,[(1,2)]]";
    let (_, types) = lib.inspect_script(format!("{src}\n0").into()).unwrap();
    assert_eq!(
        types,
        [(
            "f".into(),
            Some("bool -> array (array (int | (int, int)) | (int, int))".into())
        )]
    );
    assert_eq!(
        run(&format!("{src}\n(f true, f false)")).0,
        ["([[1], [(1, 2)]], [(3, 4), [(1, 2)]])"]
    );
}

#[test]
fn a_delayed_pattern_keeps_a_scalar_in_the_join_only_at_the_result() {
    let lib = Prelude::standard().unwrap();
    let src = "pub f(x:(int,int))(y:int)=case [x,y]: [v,..] -> (v,y), [] -> (y,y)";
    let (_, types) = lib.inspect_script(format!("{src}\n0").into()).unwrap();
    assert_eq!(
        types,
        [(
            "f".into(),
            Some("(int, int) -> int -> ((int | (int, int)), int)".into())
        )]
    );
    assert_eq!(run(&format!("{src}\nf (1,2) 3")).0, ["((1, 2), 3)"]);
}

#[test]
fn append_does_not_hide_a_missing_field_on_a_mixed_element() {
    let lib = Prelude::standard().unwrap();
    for items in [
        "[(1,2),x,y]",
        "[(1,2)]+[x]+[y]",
        "[{n:2,}]+[x]+[y]",
        "[just 1]+[x]+[y]",
    ] {
        for use_site in ["xs[0].n", r"xs.map (\v -> v.n)"] {
            let src =
                format!("pub f(x:list int)(y:list int)=\n    my xs={items}\n    {use_site}\n0");
            let error = lib.compile_script(src.clone().into()).err().expect(&src);
            assert_eq!(error.cause, Cause::InconsistentTypes, "{src}");
        }
    }
}

#[test]
fn a_second_selection_preserves_the_inner_interval_across_reads() {
    let lib = Prelude::standard().unwrap();
    for via in [
        "[[v]][0][0]",
        r"([v].map (\t -> t))[0]",
        "case (if b: (1,just v) else: (1,nil)).1: just t -> t, nil -> 0",
    ] {
        let source = format!(
            "pub f(b:bool)(x:list int)(y:list int)=
    my v = if b: x else: 0
    my z = {via}
    [just z]+[just y]"
        );
        let (_, tys) = lib.inspect_script(format!("{source}\n0").into()).unwrap();
        assert_eq!(
            tys,
            [(
                "f".into(),
                Some("bool -> list int -> list int -> list (opt (int | list int))".into())
            )],
            "{source}"
        );
        assert_eq!(
            run(&format!("{source}\n(f true [1] [3], f false [1] [3])")).0,
            ["([opt::just [1], opt::just [3]], [opt::just 0, opt::just [3]])"],
            "{source}"
        );
        let bad = format!("{}\n0", source.replace("y:list int", "y:list (int,int)"));
        let err = lib.compile_script(bad.clone().into()).err().expect(&bad);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{bad}");
    }
}

#[test]
fn a_sibling_union_cannot_mask_conflicting_sequence_intervals() {
    let lib = Prelude::standard().unwrap();
    for expr in [
        "[(x,[1]),(y,(1,2)),(x,[2])]",
        "[(x,just 1),(y,[2])]+[(x,(3,4))]",
        "if b: [(x,just 1)] else: [(y,(1,2)),(x,[2])]",
        "[(x,just 1),(y,just [1])]",
        "[{a:x,b:just (1,2)},{a:y,b:just [2]}]",
        "my $xs=[(x,0)]\n    &xs[0]=(y,[1])\n    &xs[0]=(x,1)\n    $xs",
    ] {
        for (left, right) in [("int", "float"), ("(int,int)", "(int,int,int)")] {
            let src = format!("pub f(b:bool)(x:list {left})(y:list {right})=\n    {expr}\n0");
            let err = lib.compile_script(src.clone().into()).err().expect(&src);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
}

#[test]
fn a_sibling_can_mix_constructors_with_a_fixed_sequence() {
    let lib = Prelude::standard().unwrap();
    for (expr, ty, out) in [
        (
            "[(x,just 1),(y,just [1])]",
            "array (list int, opt (int | array int))",
            "[([1], opt::just 1), ([3], opt::just [1])]",
        ),
        (
            "[{a:x,b:just (1,2)},{a:y,b:just [2]}]",
            "array {a: list int, b: opt ((int, int) | array int)}",
            "[{a: [1], b: opt::just (1, 2)}, {a: [3], b: opt::just [2]}]",
        ),
        (
            "my $xs=[(x,0)]\n    &xs[0]=(y,[1])\n    &xs[0]=(x,1)\n    $xs",
            "list (list int, (int | array int))",
            "[([1], 1)]",
        ),
        (
            "my $xs=[(x,0)]\n    &xs[0]=(y,(1,2))\n    $xs",
            "list (list int, (int | (int, int)))",
            "[([3], (1, 2))]",
        ),
    ] {
        let src = format!("pub f(x:list int)(y:list int)=\n    {expr}");
        let (_, types) = lib.inspect_script(format!("{src}\n0").into()).unwrap();
        assert_eq!(
            types,
            [("f".into(), Some(format!("list int -> list int -> {ty}")))],
            "{src}"
        );
        assert_eq!(run(&format!("{src}\nf [1] [3]")).0, [out], "{src}");
    }
}

#[test]
fn a_third_alternative_keeps_components_shared_by_the_first_two() {
    let lib = Prelude::standard().unwrap();
    for expr in [
        "[(1,x),(2,y),0]",
        "[0]+[(1,x)]+[(2,y)]",
        "[(1,x),(0,),(2,y)]",
        "[(1,{a:x,b:0}),(2,{a:y,c:1}),0]",
        "my $xs=[(1,x),0]\n    &xs[0]=(2,y)\n    $xs",
    ] {
        for (left, right) in [("int", "float"), ("(int,int)", "(int,int,int)")] {
            let src = format!("pub f(x:list {left})(y:list {right})=\n    {expr}\n0");
            let err = lib.compile_script(src.clone().into()).err().expect(&src);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
    // The two products can remain separate lower bounds. Their .1
    // slots still share a sequence, even with a scalar in the same array.
    let src = "pub f(x:list int)(y:list int)=[(1,x),(2,y),0]";
    let (_, types) = lib.inspect_script(format!("{src}\n0").into()).unwrap();
    assert_eq!(
        types,
        [(
            "f".into(),
            Some("list int -> list int -> array (int | (int, list int))".into())
        )]
    );
    assert_eq!(
        run(&format!("{src}\nf [1] [3]")).0,
        ["[(1, [1]), (2, [3]), 0]"]
    );
}

#[test]
fn a_write_retains_the_other_tuple_arities_and_the_saved_value() {
    let lib = Prelude::standard().unwrap();
    let src = "pub f(b:bool)(x:list int)(y:list int)=
    my v=if b: x else: 0
    my $xs=[(1,v),(0,)]
    my old = $xs
    &xs[if b: 0 else: 1]=(2,y)
    (old, $xs)";
    let (_, types) = lib.inspect_script(format!("{src}\n0").into()).unwrap();
    let list = "list ((int, (int | list int)) | (int,))";
    assert_eq!(
        types,
        [(
            "f".into(),
            Some(format!("bool -> list int -> list int -> ({list}, {list})"))
        )]
    );
    assert_eq!(
        run(&format!("{src}\n(f true [1] [3], f false [1] [3])")).0,
        ["(([(1, [1]), (0,)], [(2, [3]), (0,)]), ([(1, 0), (0,)], [(1, 0), (2, [3])]))"]
    );
    let bad = format!("{}\n0", src.replace("y:list int", "y:list float"));
    let error = lib.compile_script(bad.clone().into()).err().expect(&bad);
    assert_eq!(error.cause, Cause::InconsistentTypes);
}

#[test]
fn captures_share_a_whole_sequence_center_even_across_a_second_local() {
    let call = "(f true [(1,2)] [(3,4,5)],f false [(1,2)] [(3,4,5)])";
    for body in [
        "my pick a=if b: x else: a\n    pick y",
        "my pick ()=if b: x else: y\n    pick ()",
        "my pick a=if b: x else: a\n    my g z=pick z\n    g y",
    ] {
        let src = format!("pub f(b:bool)(x:list (int,int))(y:list (int,int,int))=\n    {body}");
        for end in ["0", call] {
            let bad = format!("{src}\n{end}");
            assert_eq!(
                compile(&bad).err().expect(&bad).cause,
                Cause::InconsistentTypes,
                "{bad}"
            );
        }
        let same = src.replace("int,int,int", "int,int");
        let good = call.replace("3,4,5", "3,4");
        assert_eq!(run(&format!("{same}\n{good}")).0, ["([(1, 2)], [(3, 4)])"]);
    }
}

#[test]
fn capturing_a_receiver_does_not_identify_two_independent_reads() {
    let lib = Prelude::standard().unwrap();
    for body in [
        "my pick a=if b: x[0] else: a\n    pick y[0]",
        "my pick ()=if b: x[0] else: y[0]\n    pick ()",
        "my pick a=if b: x[0] else: a\n    my g z=pick z\n    g y[0]",
    ] {
        let src = format!("pub f(b:bool)(x:list (int,int))(y:list (int,int,int))=\n    {body}");
        let (_, types) = lib.inspect_script(format!("{src}\n0").into()).unwrap();
        let ty =
            "bool -> list (int, int) -> list (int, int, int) -> ((int, int) | (int, int, int))";
        assert_eq!(types, [("f".into(), Some(ty.into()))], "{src}");
        let call = "(f true [(1,2)] [(3,4,5)],f false [(1,2)] [(3,4,5)])";
        assert_eq!(run(&format!("{src}\n{call}")).0, ["((1, 2), (3, 4, 5))"]);
    }
}

#[test]
fn a_list_field_read_does_not_require_an_anonymous_record() {
    let read = "struct p {a:list int}\nour f x=x.a[0]+1";
    assert_eq!(run(&format!("{read}\nf (p {{a:[1]}})")).0, ["2"]);
    assert_eq!(run(&format!("{read}\nf {{a:[2],}}")).0, ["3"]);
    let missing = format!("{read}\nstruct q {{b:list int}}\nf (q {{b:[1]}})");
    assert!(compile(&missing).is_err());
}
