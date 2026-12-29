//! §3c.1. FoldChoice.tagged_private covers a captured heterogeneous
//! seed. Exercise the source-level layout selection and the VM too.
use super::*;

#[test]
fn a_fold_preserves_its_seeds_alternatives_and_sequence_interval() {
    let src = r#"pub f(b:bool)(x:list int)(y:list int)=
    my v=if b: x else: 0
    my z=[v].fold v (\a t -> t)
    [z,y]"#;
    let lib = Prelude::standard().unwrap();
    let (_, types) = lib.inspect_script(format!("{src}\n0").into()).unwrap();
    assert_eq!(
        types,
        [(
            "f".into(),
            Some("bool -> list int -> list int -> array (int | list int)".into())
        )]
    );
    assert_eq!(
        run(&format!("{src}\n(f true [1] [3], f false [1] [3])")).0,
        ["([[1], [3]], [0, [3]])"]
    );
    let bad = src.replace("y:list int", "y:list str");
    let err = lib
        .compile_script(format!("{bad}\n0").into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[test]
fn a_product_update_reads_both_old_packets_before_the_first_write() {
    for (step, pair, unpair) in [
        (r"\(a,c) _ -> (c,a)", "(v,w)", "u"),
        (r"\r _ -> {a:r.c,c:r.a}", "{a:v,c:w}", "(u.a,u.c)"),
    ] {
        let src = format!(
            r#"my f(b:bool)(x:list int)(xs:list int)=
    my v=if b: x else: 0
    my w=if b: 0 else: x
    my u=xs.fold {pair} ({step})
    ({unpair},v,w)
f true [7] []
f true [7] [1]
f false [7] [1,2]"#
        );
        assert_eq!(
            run(&src).0,
            [
                "(([7], 0), [7], 0)",
                "((0, [7]), [7], 0)",
                "((0, [7]), 0, [7])"
            ],
            "{src}"
        );
    }
}

#[test]
fn neither_empty_inputs_nor_snapshots_add_callback_effects() {
    let src = r#"my f(b:bool)(x:list int)(xs:list int)=
    my v=if b: x else: 0
    my w=if b: 0 else: x
    my $n=0
    my u=xs.fold v: \a i -> {&n=$n+1; if i==1: w else: a}
    ($n,u,v)
(f true [7] [],f false [7] [1,2,3])"#;
    assert_eq!(run(src).0, ["((0, [7], [7]), (3, [7], 0))"]);
}

#[test]
fn a_staged_fold_owns_a_fresh_accumulator_on_each_call() {
    let src = r#"my f(b:bool)(x:list int)(xs:list int)=
    my v=if b: x else: 0
    my w=if b: 0 else: x
    my u=xs.fold v
    my a=u (\a i -> if i==1: w else: a)
    (a,v,u (\a i -> a))
(f true [7] [],f true [7] [1,2])"#;
    assert_eq!(run(src).0, ["(([7], [7], [7]), (0, [7], [7]))"]);
}

#[test]
fn one_constructor_can_capture_a_pair_or_an_integer() {
    let src = r#"my f(b:bool)(xs:list int)=
    my v=if b: just (1,2) else: just 1
    my w=if b: just 1 else: just (1,2)
    xs.fold v (\a i -> if i==1: w else: a)
(f true [],f false [],f true [1,2],f false [1,2])"#;
    assert_eq!(
        run(src).0,
        ["(opt::just (1, 2), opt::just 1, opt::just 1, opt::just (1, 2))"]
    );
}

#[test]
fn only_the_disagreeing_leaf_needs_a_packet() {
    let src = r#"my f(b:bool)(x:list int)(xs:list int)=
    my v=if b: just {a:just (x,4),b:5} else: just {a:just (0,4),b:5}
    my w=if b: just {a:just (0,4),b:3} else: just {a:just (x,4),b:3}
    xs.fold v (\a i -> if i==1: w else: a)
f true [7] []
f false [7] []
f true [7] [1,2]
f false [7] [1,2]"#;
    assert_eq!(
        run(src).0,
        [
            "opt::just {a: opt::just ([7], 4), b: 5}",
            "opt::just {a: opt::just (0, 4), b: 5}",
            "opt::just {a: opt::just (0, 4), b: 3}",
            "opt::just {a: opt::just ([7], 4), b: 3}",
        ]
    );
}

#[test]
fn capturing_a_packet_does_not_authorize_an_invalid_projection_or_annotation() {
    for src in [
        r#"pub f(b:bool)(xs:list int)=
    my v=if b: (1,2) else: (1,2,3)
    my u=xs.fold v (\a i -> a)
    u.0
f true []"#,
        r#"pub f(b:bool)(x:list int)(xs:list int)=
    my v=if b: x else: 0
    my u:int=xs.fold v (\a t -> a)
    u
f true [1] []"#,
    ] {
        let error = compile(src).err().expect(src);
        assert_eq!(error.cause, Cause::InconsistentTypes, "{src}");
    }
}

fn check_fold(src: &str, expected: &str, call: &str, roots: &str) {
    let lib = Prelude::standard().unwrap();
    let (_, types) = lib.inspect_script(format!("{src}\n0").into()).unwrap();
    assert_eq!(types, [("f".into(), Some(expected.into()))], "{src}");
    assert_eq!(run(&format!("{src}\n{call}")).0, [roots], "{src}");
}

#[test]
fn the_step_contributes_a_lower_bound_even_when_the_seed_is_a_scalar() {
    for body in [
        r"xs.fold 0 (\a i -> if i==1: x else: a)",
        r"my step=xs.fold 0
    step (\a i -> x)",
    ] {
        check_fold(
            &format!("pub f(x:list int)(xs:list int)=\n    {body}"),
            "list int -> list int -> (int | list int)",
            "(f [7] [],f [7] [1],f [7] [1,2])",
            "(0, [7], [7])",
        );
    }
    check_fold(
        r"pub f(x:list int)=[0,x,0].fold 0 (\a i -> i)",
        "list int -> (int | list int)",
        "f [7]",
        "0",
    );
}

#[test]
fn an_open_wrapper_specializes_from_real_steps_only() {
    check_fold(
        r"my run ys z step=ys.fold z step
pub f(x:list int)(xs:list int)=
    my $n=0
    my u=run xs 0: \a i -> {&n=$n+1; if i==1: x else: a}
    ($n,u)",
        "list int -> list int -> (int, (int | list int))",
        "(f [7] [],f [7] [1],f [7] [1,2])",
        "((0, 0), (1, [7]), (2, [7]))",
    );
}

#[test]
fn the_join_under_a_constructor_survives_a_polymorphic_wrapper() {
    check_fold(
        r"my put ys v w=ys.fold (just w) (\a i -> just v)
pub f(x:list int)(xs:list int)=put xs x 0",
        "list int -> list int -> opt (int | list int)",
        "(f [7] [],f [7] [1],f [7] [1,2])",
        "(opt::just 0, opt::just [7], opt::just [7])",
    );
    check_fold(
        r"my apply ys v w=
    my out a i=if i==1: (just v,2) else: a
    ys.fold (just w,2) out
pub f(x:list int)(xs:list int)=apply xs x 0",
        "list int -> list int -> (opt (int | list int), int)",
        "(f [7] [],f [7] [1],f [7] [1,2])",
        "((opt::just 0, 2), (opt::just [7], 2), (opt::just [7], 2))",
    );
}

#[test]
fn a_fold_can_return_either_tuple_but_cannot_project_different_widths() {
    let src = r"pub f(xs:list int)=xs.fold (1,2) (\a i -> (3,4,5))";
    check_fold(
        src,
        "list int -> ((int, int) | (int, int, int))",
        "(f [],f [7])",
        "((1, 2), (3, 4, 5))",
    );
    let bad = format!("{src}\n(f []).0");
    assert_eq!(
        compile(&bad).err().expect(&bad).cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn the_back_edge_cannot_hide_a_fixed_sequence_conflict() {
    for (v, w) in [
        ("x", "y"),
        ("just {a:just (x,4),b:5}", "just {a:just (y,4),b:5}"),
    ] {
        let src = format!(
            r"pub f(b:bool)(x:list int)(y:list str)(xs:list int)=
    my v={v}
    my w={w}
    xs.fold (if b: v else: 0) (\a i -> w)
0"
        );
        assert_eq!(
            compile(&src).err().expect(&src).cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn mapping_a_choice_keeps_the_callback_order_and_runs_no_probe() {
    check_fold(
        r"pub f(xs:list int)=
    my $n=0
    my step i={&n=$n*10+i; if i==1: (i,2) else: (i,4,5)}
    my r=xs.map step
    ($n,r)",
        "list int -> (int, list ((int, int) | (int, int, int)))",
        "(f [],f [1,2,3],f [2,1])",
        "((0, []), (123, [(1, 2), (2, 4, 5), (3, 4, 5)]), (21, [(2, 4, 5), (1, 2)]))",
    );
    check_fold(
        r"pub f(xs:list int)=xs.fold [] (\a i -> a + [if i==1: (i,2) else: (i,4,5)])",
        "list int -> list ((int, int) | (int, int, int))",
        "(f [],f [1,2,3])",
        "([], [(1, 2), (2, 4, 5), (3, 4, 5)])",
    );
}

#[test]
fn a_mapped_option_can_change_tuple_width_without_boxing_its_sibling() {
    let body = "if b: ({a:just (i,2),n:i}) else: ({a:just (i,4,5),n:i})";
    for declaration in [
        format!("my pick i={body}"),
        format!(r"my pick=(\i -> {body})"),
    ] {
        let src = format!("pub f(b:bool) xs=\n    {declaration}\n    xs.map pick");
        check_fold(
            &src,
            "bool -> 'a -> list {a: opt (('b, int, int) | ('b, int)), n: 'b} where 'a: Fold(item = 'b)",
            r"my u=f false [1,2]
my v=f true [(1,2),(3,4)]
(u.map (\r -> r.n+1),v.map (\r -> r.n.0),u[1].a,v[1].a)",
            "([2, 3], [1, 3], opt::just (2, 4, 5), opt::just ((3, 4), 2))",
        );
        let bad = format!(
            r"{src}
my z=f true [1,2]
case z[0].a:
    just p -> p.0
    none -> 0"
        );
        assert_eq!(
            compile(&bad).err().expect(&bad).cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn a_tagged_inner_array_is_selected_before_repacking_its_elements() {
    let src = r"pub f(b:bool) xs=xs.map (\i -> if b: [[(i,2)]] else: [[(i,4,5)]])";
    check_fold(
        src,
        "bool -> 'a -> list (array (array (('b, int) | ('b, int, int)))) where 'a: Fold(item = 'b)",
        "(f true [1],f false [2,3])",
        "([[[(1, 2)]]], [[[(2, 4, 5)]], [[(3, 4, 5)]]])",
    );
    let bad = format!("{src}\nmy z=f true [1,2]\nz[0][0][0].0");
    assert_eq!(
        compile(&bad).err().expect(&bad).cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn a_tag_on_the_mapped_payload_does_not_relax_an_inner_list_interval() {
    let bad = r#"pub f(b:bool)(x:list int)(y:list str)(xs:list int)=
    my pick i=if b: ({a:just (i,2),n:x}) else: ({a:just (i,4,5),n:y})
    xs.map pick
f true [1] ["s"] [0]"#;
    assert_eq!(
        compile(bad).err().expect(bad).cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn a_replacement_through_a_record_key_preserves_both_tuple_witnesses() {
    let src = r"my f(b:bool) xs=
    my pick i=if b: ({a:just (i,2),n:i}) else: ({a:just (i,4,5),n:i})
    xs.map pick
my $z=f true [1,2]
my old = $z
&z[0]={a:just (1,5,6),n:3}";
    assert_eq!(
        run(&format!(
            r"{src}
(old[0].a,$z[0].a,$z.map (\r -> r.n+1))"
        ))
        .0,
        ["()", "(opt::just (1, 2), opt::just (1, 5, 6), [4, 3])"]
    );
    let bad = format!(
        r"{src}
$z.map (\r -> case r.a: just p -> p.0, none -> 0)"
    );
    assert_eq!(
        compile(&bad).err().expect(&bad).cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn a_record_cell_can_replace_one_tuple_choice_without_pinning_the_others() {
    let src = r"my x:list (int,int)=[(1,2)]
my y:list (int,int,int)=[(2,3,4)]
my $z=[{a:x[0],n:1},{a:y[0],n:2}]
&z[0]={a:y[0],n:3}";
    assert_eq!(
        run(&format!("{src}\n$z")).0,
        ["()", "[{a: (2, 3, 4), n: 3}, {a: (2, 3, 4), n: 2}]"]
    );
    // Even overwriting the last pair does not type earlier snapshots
    // as triples. A fixed inner list imposes its own upper bound.
    for bad in [
        format!("{src}\n$z[0].a.0"),
        format!("{src}\nmy (i,j,k) = $z[0].a\ni"),
        r"my x:list (int,int)=[(1,2)]
my y:list (int,int,int)=[(2,3,4)]
my $z=[{a:x,n:1}]
&z[0]={a:y,n:3}"
            .into(),
        "my $z:list {a:(int,int),n:int}=[{a:(1,2),n:1}]\n&z[0]={a:(3,4,5),n:7}".into(),
    ] {
        assert_eq!(
            compile(&bad).err().expect(&bad).cause,
            Cause::InconsistentTypes
        );
    }
}
