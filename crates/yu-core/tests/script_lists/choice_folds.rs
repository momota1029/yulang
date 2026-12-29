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

#[test]
fn mapped_siblings_use_the_capture_at_each_application() {
    // MappedColumns.observe_map holds at a fixed layout. The same
    // definition must obtain different layouts from these closures.
    let reply = "if b: ({a:(i,2),b:n}) else: ({a:(i,4,5),b:n})";
    for body in [
        format!(r"xs.map (\i -> {reply})"),
        format!("my pick i={reply}\n    my visit=pick\n    xs.map visit"),
        format!("my pick=(\\i -> {reply})\n    xs.map pick"),
        format!(r"xs.fold [] (\a i -> a + [{reply}])"),
        format!("my step=(\\a i -> a + [{reply}])\n    xs.fold [] step"),
    ] {
        check_fold(
            &format!("pub f(b:bool) n xs=\n    {body}"),
            "bool -> 'a -> 'b -> list {a: (('c, int) | ('c, int, int)), b: 'a} where 'b: Fold(item = 'c)",
            r#"my p=f true 42 [1,2]
my q=f false (42,0) [3,4]
(p.map (\r -> r.b+1),q.map (\r -> r.b.0+2),f true "s" [])"#,
            "([43, 43], [44, 44], [])",
        );
    }
}

#[test]
fn partial_mapper_binders_keep_their_own_layout_and_type() {
    check_fold(
        "pub f n b i=if b: ({a:(i,2),b:n}) else: ({a:(i,4,5),b:n})",
        "'a -> bool -> 'b -> {a: (('b, int) | ('b, int, int)), b: 'a}",
        r#"my g=f (42,3)
my p=[1,2].map (f 40 true)
my q=[3,4].map (g false)
(p.map (\r -> r.b+1),q.map (\r -> r.b.0+2),[].map (f "s" true))"#,
        "([41, 41], [44, 44], [])",
    );
    let src = r"pub f(b:bool) n xs=
    my pick i=if b: ({a:(i,2),b:n}) else: ({a:(i,4,5),b:n})
    xs.map pick";
    for (capture, read, cause) in [
        ("42", "r.a.0", Cause::InconsistentTypes),
        (
            "42",
            "r.b.0",
            Cause::Branch(yu_core::recursive::branch::Error::Inconsistent),
        ),
        ("(42,7)", "r.b+1", Cause::InconsistentTypes),
    ] {
        let bad = format!("{src}\nmy p=f true {capture} [1,2]\np.map (\\r -> {read})");
        assert_eq!(compile(&bad).err().expect(&bad).cause, cause, "{bad}");
    }
}

#[test]
fn neither_ordinary_nor_tagged_inputs_replace_the_other_fields() {
    check_fold(
        r"pub f(b:bool) n xs=
    xs.map (\i -> if b: ({a:(i,2),b:n,c:i}) else: ({a:(i,4,5),b:n,c:i}))",
        "bool -> 'a -> 'b -> list {a: (('c, int) | ('c, int, int)), b: 'a, c: 'c} where 'b: Fold(item = 'c)",
        r"my p=f true 42 [(1,3),(2,4)]
my q=f false (42,0) [3,4]
(p.map (\r -> r.b+r.c.1),q.map (\r -> r.b.0+r.c))",
        "([45, 46], [45, 46])",
    );
    check_fold(
        r"pub f(b:bool) xs=
    my pick i=if b: ({a:(i,2),b:i}) else: ({a:(i,4,5),b:i})
    xs.map pick",
        "bool -> 'a -> list {a: (('b, int) | ('b, int, int)), b: 'b} where 'a: Fold(item = 'b)",
        r"my z=f true [1,2]
my u=f false z
u.map (\r -> r.b.b+1)",
        "[2, 3]",
    );
}

#[test]
fn repeated_selections_keep_their_path_to_a_partial_argument() {
    // The definition of pick sees an open position with a record
    // requirement. Both occurrences of k select the same column.
    check_fold(
        "my pick b n i=if b: ({a:(i,2),b:n.0.k}) else: ({a:(i,4,5),b:n.0.k})
pub f(b:bool) (n:({k:int},int)) xs=xs.map (pick b n)",
        "bool -> ({k: int}, int) -> 'a -> list {a: (('b, int) | ('b, int, int)), b: int} where 'a: Fold(item = 'b)",
        r"my z=f false (({k:42,}),1) [1,2]
z.map (\r -> r.b+1)",
        "[43, 43]",
    );
    let src = r"pub f(b:bool) n xs=
    xs.map (\i -> if b: ({a:(i,2),b:n.0}) else: ({a:(i,4,5),b:n.0}))";
    let good = format!(
        r"{src}
my p=f true (41,42) [1,2]
my q=f false ((41,2),42,43) [3,4]
(p.map (\r -> r.b+1),q.map (\r -> r.b.0+2))"
    );
    assert_eq!(run(&good).0, ["([42, 42], [43, 43])"]);
    let bad = format!("{src}\nf true ([(1,2)]+[(3,4,5)])[0] [1,2]");
    assert_eq!(
        compile(&bad).err().expect(&bad).cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn an_inner_tag_survives_a_second_map_and_a_captured_index() {
    let src = r"pub f(b:bool) n xs=
    my pick i=if b: ({a:(i,2),b:n}) else: ({a:(i,4,5),b:n})
    xs.map pick
my p=f true 42 [1,2]
my z=f false p [3,4]
my t=f true [{a:(1,2),b:42},{a:(2,4,5),b:42}] [5,6]";
    let good = format!(
        r"{src}
(z.map (\r -> r.b[1].b+1),t.map (\r -> r.b[1].b+1))"
    );
    assert_eq!(run(&good).0, ["([43, 43], [43, 43])"]);
    for v in ["z", "t"] {
        let bad = format!(
            r"{src}
{v}.map (\r -> r.b[1].a.0)"
        );
        assert_eq!(
            compile(&bad).err().expect(&bad).cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn an_item_projection_uses_its_supplied_columns_before_free_ones() {
    check_fold(
        r"pub f(b:bool)(xs:list (int,int))=
    xs.map (\i -> if b: ({a:(i,2),b:i.0}) else: ({a:(i,4,5),b:i.0}))",
        "bool -> list (int, int) -> list {a: (((int, int), int) | ((int, int), int, int)), b: int}",
        r"my z=f false [(1,42),(2,43)]
z.map (\r -> r.b+1)",
        "[2, 3]",
    );
    check_fold(
        r"pub f(b:bool) xs=
    xs.fold [] (\a i -> a+[if b: ({a:(i,2),b:i.k}) else: ({a:(i,4,5),b:i.k})])",
        "bool -> 'a -> list {a: (({k: 'b}, int) | ({k: 'b}, int, int)), b: 'b} where 'a: Fold(item = {k: 'b})",
        r"my z=f false [({k:1,}),({k:2,})]
z.map (\r -> r.b+1)",
        "[2, 3]",
    );
}

#[test]
fn different_inputs_can_supply_equal_layouts_at_one_call() {
    // ColumnApplications.reusable_iff. The type variables stay
    // independent, even for the two calls with equal physical rows.
    let src = r"pub f(b:bool) n m xs=
    xs.map (\i -> if b: ({a:(i,2),b:n}) else: ({a:(i,4,5),b:m}))";
    check_fold(
        src,
        "bool -> 'a -> 'b -> 'c -> list {a: (('d, int) | ('d, int, int)), b: ('a | 'b)} where 'c: Fold(item = 'd)",
        r#"my p=f true 41 13 [1,2]
my q=f false (41,42) (13,14) [3,4]
my r=f false 41 "s" [5,6]
my t=f true 41 (13,14) [7,8]
(p.map (\r -> r.b+1),q.map (\r -> r.b.1+1),r.map (\v -> v.b),t.map (\v -> v.b))"#,
        r#"([42, 42], [15, 15], ["s", "s"], [41, 41])"#,
    );
    let bad = format!(
        r#"{src}
my p=f false 41 "s" [1,2]
p.map (\r -> r.b+1)"#
    );
    assert_eq!(
        compile(&bad).err().expect(&bad).cause,
        Cause::Branch(yu_core::recursive::branch::Error::Inconsistent)
    );
    let bad = format!(
        r"{src}
my p=f true (1,2) (3,4,5) [1,2]
p.map (\r -> r.b.0)"
    );
    assert_eq!(
        compile(&bad).err().expect(&bad).cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn equal_columns_can_be_supplied_by_the_item_or_a_constant() {
    check_fold(
        r"pub f(b:bool) n xs=
    xs.fold [] (\a i -> a+[if b: ({a:(i,2),b:n}) else: ({a:(i,4,5),b:i})])",
        "bool -> 'a -> 'b -> list {a: (('c, int) | ('c, int, int)), b: ('a | 'c)} where 'b: Fold(item = 'c)",
        r"my p=f true (41,42) [(5,6),(7,8)]
my q=f false (41,42) [(5,6),(7,8)]
(p.map (\r -> r.b.1+1),q.map (\r -> r.b.1+1))",
        "([43, 43], [7, 9])",
    );
    check_fold(
        r"pub f(b:bool) n xs=
    my pick i=if b: ({a:(i,2),b:n}) else: ({a:(i,4,5),b:1})
    xs.map pick",
        "bool -> 'a -> 'b -> list {a: (('c, int) | ('c, int, int)), b: ('a | int)} where 'b: Fold(item = 'c)",
        r"my p=f true 41 [1,2]
my q=f false 41 [3,4]
(p.map (\r -> r.b+1),q.map (\r -> r.b+1))",
        "([42, 42], [2, 2])",
    );
}

#[test]
fn a_capture_stops_only_its_own_paths() {
    // The environment of pick contains p. Its field k may originate
    // from either parameter. A separate use of n must still see n.
    for (right, expected) in [
        ("p.k", "([14, 14], [14, 14])"),
        ("n.k", "([14, 14], [42, 42])"),
    ] {
        let src = format!(
            "pub f(b:bool)(which:bool) n m xs=
    my p=if which: n else: m
    my pick i=if b: ({{a:(i,2),b:p.k}}) else: ({{a:(i,4,5),b:{right}}})
    xs.map pick"
        );
        check_fold(
            &src,
            "bool -> bool -> {k: 'a} -> {k: 'b} -> 'c -> list {a: (('d, int) | ('d, int, int)), b: ('a | 'b)} where 'c: Fold(item = 'd)",
            r"my x=f true false ({k:41,}) ({k:13,}) [1,2]
my y=f false false ({k:41,}) ({k:13,}) [3,4]
(x.map (\r -> r.b+1), y.map (\r -> r.b+1))",
            expected,
        );
        let bad = format!(
            r"{src}
my v=f true false ({{k:(1,2),}}) ({{k:(3,4,5),}}) [1,2]
v.map (\r -> r.b.0)"
        );
        assert_eq!(
            compile(&bad).err().expect(&bad).cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn a_known_tuple_width_survives_a_field_demand_on_its_item() {
    for body in [
        r"xs.map (\i -> if b: ({a:(i,2),b:i.k}) else: ({a:(i,4,5),b:i.k}))",
        r"my pick i=case b: true -> ({a:(i,2),b:i.k}), false -> ({a:(i,4,5),b:i.k})
    xs.map pick",
    ] {
        let src = format!("pub f(b:bool) xs=\n    {body}");
        check_fold(
            &src,
            "bool -> 'a -> list {a: (({k: 'b}, int) | ({k: 'b}, int, int)), b: 'b} where 'a: Fold(item = {k: 'b})",
            r"my p=f true [({k:1,}),({k:2,})]
my q=f false [({k:4,}),({k:5,})]
(p.map (\r -> r.b+1),q.map (\r -> r.b+1))",
            "([2, 3], [5, 6])",
        );
        let bad = format!(
            r"{src}
my z=f false [({{k:1,}})]
z.map (\r -> r.a.0)"
        );
        assert_eq!(
            compile(&bad).err().expect(&bad).cause,
            Cause::InconsistentTypes
        );
        // Splitting the arities must keep the input requirement.
        let missing = format!("{src}\nf true [({{j:1,}})]");
        assert!(compile(&missing).is_err(), "{missing}");
    }
}

#[test]
fn an_open_product_reuses_only_complete_matching_paths() {
    let src = r"pub f(b:bool) n xs=
    xs.map (\i -> if b: ({a:(i,2),b:n}) else: ({a:(i,4,5),b:i}))";
    // One side is a captured product, the other a loop's fixed row.
    check_fold(
        src,
        "bool -> 'a -> 'b -> list {a: (('c, int) | ('c, int, int)), b: ('a | 'c)} where 'b: Fold(item = 'c)",
        r"my p=f true (41,42) [(13,(14,15))]
my q=f false (41,42) [(13,(14,15))]
my r=f false ({x:41,y:42}) [({x:13,y:(14,15)})]
(p.map (\v -> v.b.0+1),q.map (\v -> v.b.0+1),q.map (\v -> v.b),r.map (\v -> v.b.x+1))",
        "([42], [14], [(13, (14, 15))], [14])",
    );
    for (item, path) in [("(13,(14,15))", "1.0"), ("(13,14,15)", "0")] {
        let bad = format!(
            r"{src}
my q=f false (41,42) [{item}]
q.map (\r -> r.b.{path})"
        );
        assert_eq!(
            compile(&bad).err().expect(&bad).cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn overwriting_one_arm_preserves_the_other_sibling_paths() {
    let src = r"my f(c:bool) n m xs=
    xs.map (\i -> if c: ({a:(i,2),b:n}) else: ({a:(i,4,5),b:m}))
my $z=f true (41,42) (13,(14,15)) [1,2]
my old = $z
&z[0]={a:(5,8,9),b:(19,(20,21))}";
    assert_eq!(
        run(&format!(
            r"{src}
my first = case $z: [r,..] -> r.b.0+1, [] -> 0
(old[0].b,$z[0].b,first,$z.map (\r -> case r.b: (x,y) -> x+1))"
        ))
        .0,
        ["()", "((41, 42), (19, (20, 21)), 20, [20, 42])"],
    );
    let bad = format!(
        r"{src}
$z.map (\r -> r.b.1.0)"
    );
    assert_eq!(
        compile(&bad).err().expect(&bad).cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn a_join_can_need_a_packet_only_when_instantiated() {
    // The open type has no declared choice. At a call, the two
    // inputs can occupy equal rows, partly shared rows or a packet.
    for body in [
        r"xs.map (\i -> if b: n else: m)",
        "my pick i=if b: n else: m\n    xs.map pick",
        r"xs.fold [] (\a i -> a+[if b: n else: m])",
    ] {
        let src = format!("pub f(b:bool) n m xs=\n    {body}");
        check_fold(
            &src,
            "bool -> 'a -> 'b -> 'c -> list ('a | 'b) where 'c: Fold(item = 'd)",
            r"my p=f true (41,42) (13,14) [1,2]
my q=f false (41,42) (13,(14,15)) [1,2]
my t=f false (41,42) (13,14,15) [1,2]
(p.map (\r -> r.0+1),q.map (\r -> r.0+1),t)",
            "([42, 42], [14, 14], [(13, 14, 15), (13, 14, 15)])",
        );
        let bad = format!(
            r"{src}
my t=f false (41,42) (13,14,15) [1,2]
t.map (\r -> r.0)"
        );
        assert_eq!(
            compile(&bad).err().expect(&bad).cause,
            Cause::InconsistentTypes
        );
        let fixed = format!(
            r#"{src}
my x:list int=[1]
my y:list str=["s"]
f false x y [1]"#
        );
        assert_eq!(
            compile(&fixed).err().expect(&fixed).cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn the_step_closure_supplies_a_list_field_next_to_a_tuple_choice() {
    let step = "acc + [if b: ({a:(i,2),b:[n]}) else: ({a:(i,4,5),b:[n]})]";
    for body in [
        format!(r"xs.fold ys (\acc i -> {step})"),
        format!("my step acc i={step}\n    xs.fold ys step"),
        format!("my step=(\\acc i -> {step})\n    xs.fold ys step"),
    ] {
        let src = format!("pub f(b:bool) n ys xs=\n    {body}");
        let calls = format!("{src}\nmy p=f true 41 [] [1,2]\nmy q=f false 13 [] [3,4]");
        let good = format!(
            r"{calls}
(p.map (\r -> r.b[0]+1),q.map (\r -> r.b[0]+1))"
        );
        assert_eq!(run(&good).0, ["([42, 42], [14, 14])"], "{good}");
        let bad = format!(
            r"{calls}
q.map (\r -> r.a.0)"
        );
        assert_eq!(
            compile(&bad).err().expect(&bad).cause,
            Cause::InconsistentTypes,
            "{bad}"
        );
    }
}
