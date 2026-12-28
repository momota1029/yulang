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
