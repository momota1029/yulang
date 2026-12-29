//! §3b, §3c.6, §4.1. Only the payload of just can change layout.
//! Test the observable tags, saved values and the type after matching.
use super::*;

#[test]
fn an_option_can_gain_a_payload_and_lose_it_without_mutating_old_reads() {
    let src = "my $x:opt any = nil
my before = $x
my &alias = &x
&alias = just (3,true)
my $copy = $x
&x = just [4]
(before,$copy,$x)
&x = nil
($copy,$x)";
    assert_eq!(
        run(src).0,
        [
            "()",
            "()",
            "(opt::nil, opt::just (3, true), opt::just [4])",
            "()",
            "(opt::just (3, true), opt::nil)"
        ]
    );
    assert_eq!(
        run("type slot = opt any
my $x:slot = nil
&x = just (true,3)
$x")
        .0,
        ["()", "opt::just (true, 3)"]
    );
}

#[test]
fn a_read_before_the_first_write_in_a_loop_handles_later_payloads() {
    let (roots, out) = run("my $x:opt any = just 1
for i in 0..<4:
    my old = $x
    &x = just [i]
    say: old
case $x: just v -> v, nil -> 0");
    assert_eq!(roots, ["()", "[3]"]);
    assert_eq!(out, "just 1\njust [0]\njust [1]\njust [2]\n");

    let (roots, out) = run("my $x:list (opt any) = [nil,just 2]
for i in 0..2:
    my q = $x
    &x[0] = q[1]
    &x[1] = just (i,true)
    say: q
$x");
    assert_eq!(roots, ["()", "[opt::just (1, true), opt::just (2, true)]"]);
    assert_eq!(
        out,
        "[nil, just 2]\n[just 2, just (0, true)]\n[just (0, true), just (1, true)]\n"
    );
}

#[test]
fn wrapping_an_old_packet_keeps_each_snapshot_and_groups_the_selected_payload() {
    let (roots, out) = run(r#"my $x:opt any = just "a b"
my original = $x
for i in 0..2:
    my prev = $x
    &x = just prev
    say prev
(original,$x)
case $x: just v -> v, nil -> 7"#);
    assert_eq!(
        out,
        "just \"a b\"\njust(just \"a b\")\njust just(just \"a b\")\n"
    );
    assert_eq!(
        roots,
        [
            "()",
            r#"(opt::just "a b", opt::just(opt::just opt::just(opt::just "a b")))"#,
            r#"opt::just opt::just(opt::just "a b")"#,
        ]
    );

    let (roots, _) = run("my $x:any = nil
my $y:any = nil
for i in 0..2:
    my prev = $x
    &x = just prev
    &y = prev
($x,$y)");
    assert_eq!(
        roots,
        [
            "()",
            "(opt::just opt::just(opt::just opt::nil), opt::just(opt::just opt::nil))"
        ]
    );

    let (roots, out) = run("my $xs:list (opt any) = [nil,just 5]
my &ys = &xs
for i in 0..2:
    my prev = $xs[0]
    &ys[1] = prev
    &ys[0] = just (i,prev)
    say $xs
case $xs: [just v,just w] -> (v,w), _ -> (0,1)");
    assert_eq!(
        out,
        "[just (0, nil), nil]\n[just (1, just (0, nil)), just (0, nil)]\n[just (2, just (1, just (0, nil))), just (1, just (0, nil))]\n"
    );
    assert_eq!(
        roots,
        [
            "()",
            "((2, opt::just (1, opt::just (0, opt::nil))), (1, opt::just (0, opt::nil)))"
        ]
    );

    for bad in [
        "my $x:opt any = nil\nfor i in 0..2: &x = just $x\ncase $x: just v -> v+1, nil -> 7",
        "my $x:opt int = nil\nfor i in 0..2: &x = just $x",
    ] {
        assert_eq!(
            compile(bad).err().expect(bad).cause,
            Cause::InconsistentTypes,
            "{bad}"
        );
    }
}

#[test]
fn copied_option_lists_keep_the_declared_payload_through_matching_and_mapping() {
    let src = "type dyn = any
my $xs:list (opt dyn) = [nil,just 1]
my $ys = $xs
&ys[0] = just (true,3)
&xs[1] = just [4]
($xs,$ys)
case $ys: [just v, ..tail] -> (v,tail), _ -> (0,[])";
    assert_eq!(
        run(src).0,
        [
            "()",
            "()",
            "([opt::nil, opt::just [4]], [opt::just (true, 3), opt::just 1])",
            "((true, 3), [opt::just 1])"
        ]
    );
    assert_eq!(
        run(r#"my xs:list (opt any) = [just (3,true),nil,just [7]]
xs.map (\x -> case x: just v -> v, nil -> 0)"#)
        .0,
        ["[(3, true), 0, [7]]"]
    );
}

#[test]
fn a_written_option_does_not_require_its_arity_of_earlier_roots() {
    let lib = Prelude::standard().unwrap();
    for copy in ["xs", r"xs.map (\v -> v)", r"xs.fold [] (\r v -> r+[v])"] {
        let start = format!(
            "my xs=[just (1,2)] + [just (3,4,5)]
my $a={copy}
my before = $a
&a[0]=just (3,4,5)
"
        );
        let src = format!("{start}(before,$a)");
        let script = lib.compile_script(src.clone().into()).unwrap();
        assert_eq!(
            script.run(&mut Vec::new(), 128).unwrap(),
            [
                "()",
                "([opt::just (1, 2), opt::just (3, 4, 5)], [opt::just (3, 4, 5), opt::just (3, 4, 5)])"
            ],
            "{src}"
        );
        let read = format!("{start}case $a[0]: just t -> t.0, nil -> 0");
        let err = lib.compile_script(read.clone().into()).err().expect(&read);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{read}");
    }

    let pinned = "my $a:list (opt (int,int))=[just (1,2)]\n&a[0]=just (3,4,5)\n$a";
    assert!(lib.compile_script(pinned.into()).is_err());
}

#[test]
fn nested_options_keep_the_payload_bounds_across_top_level_writes() {
    let src = "my xs=[[just (1,2)]]+[[just (3,4,5)]]
my $a=xs
my before = $a
&a[0]=[just (3,4,5)]
(before,$a)";
    assert_eq!(
        run(src).0,
        [
            "()",
            "([[opt::just (1, 2)], [opt::just (3, 4, 5)]], [[opt::just (3, 4, 5)], [opt::just (3, 4, 5)]])"
        ]
    );
}

#[test]
fn an_option_reopens_only_the_dynamic_positions_inside_its_payload() {
    assert_eq!(
        run("my $xs:list (opt {id:int,v:any})=[nil]
&xs[0] = just {id:7,v:[3]}
case $xs[0]: just r -> (r.id+1,r.v), nil -> (0,0)")
        .0,
        ["()", "(8, [3])"]
    );
    assert_eq!(
        run("my $x:opt (list any) = nil
&x = just []
my n = case $x: just v -> builtin::length v, nil -> -1
&x = just [3,(true,4)]
case $x: just v -> (n, v[1]), nil -> (0,0)")
        .0,
        ["()", "()", "(0, (true, 4))"]
    );
    assert_eq!(
        run("my $x:list {k:opt (opt any), n:int} = [{k:nil,n:4}]
my old = $x
&x[0] = {n:2,k:just (just (3,true))}
(old,$x)")
        .0,
        [
            "()",
            "([{k: opt::nil, n: 4}], [{k: opt::just(opt::just (3, true)), n: 2}])"
        ]
    );
}

#[test]
fn neither_the_constructor_nor_a_concrete_field_becomes_any() {
    for src in [
        "my $x:opt any = nil\n&x = false",
        "my $x:opt any = just 7\ncase $x: just v -> v+1, nil -> 9",
        "my $x:opt any = nil\n&x = just (3,true)\ncase $x: just (v,w) -> v, nil -> 4",
        "my $xs:list (opt any)=[nil]\n&xs[0] = 4",
        "my $xs:list (opt any)=[just 7]\ncase $xs: [just n] -> n+1, _ -> 0",
        "type dyn=any\nmy $xs:list (opt dyn)=[just 7]\ncase $xs[0]: just n -> n+1, nil -> 0",
        "type any=int\nmy $x:opt any = nil\n&x = just (7,true)",
        "my $xs:list (opt {id:int,v:any})=[nil]\n&xs[0] = just {id:false,v:1}",
        "my $x:opt (list any) = nil\nmy xs:list int=[1]\n&x = just xs",
        "my a:list (opt any)=[nil,just 3]\nmy b:list (opt int) = a",
        "my a:list (opt int)=[nil,just 3]\nmy b:list (opt any) = a",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}

#[test]
fn copied_option_items_keep_alternatives_after_selection_or_map() {
    let lib = Prelude::standard().unwrap();
    let a = "(int, int)";
    for (b, v, components, out) in [
        (
            "(int, int, int)",
            "(3,4,5)",
            "((int, int) | (int, int, int))",
            "(3, 4, 5)",
        ),
        ("int", "3", "(int | (int, int))", "3"),
    ] {
        let ty = format!("list {a} -> list {b} -> ");
        let start = format!("my id v=v\npub f(x:list {a})(y:list {b})=");
        for (body, result, value) in [
            (
                "[just x[0],just y[0]][1]",
                format!("opt {components}"),
                format!("opt::just {out}"),
            ),
            (
                "[id (just x[0]),id (just y[0])].map id",
                format!("list (opt {components})"),
                format!("[opt::just (1, 2), opt::just {out}]"),
            ),
        ] {
            let src = format!("{start}{body}\nf [(1,2)] [{v}]");
            let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
            assert_eq!(
                types,
                [("f".into(), Some(format!("{ty}{result}")))],
                "{src}"
            );
            assert_eq!(script.run(&mut vec![], 128).unwrap(), [value], "{src}");
        }
    }
}

#[test]
fn option_payloads_of_different_kinds_keep_their_values_across_branches() {
    let lib = Prelude::standard().unwrap();
    let src = "pub f(b:bool)(xs:list int)=if b: [just xs] else: [just 0]\n(f true [3],f false [3])";
    let (script, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(
        types,
        [(
            "f".into(),
            Some("bool -> list int -> array (opt (int | list int))".into())
        )]
    );
    assert_eq!(
        script.run(&mut vec![], 128).unwrap(),
        ["([opt::just [3]], [opt::just 0])"]
    );
}

#[test]
fn mapped_options_preserve_nonempty_leaves_inside_nested_columns() {
    let lib = Prelude::standard().unwrap();
    let src = "my id v=v\npub f(x:list (int,int))(y:list int)=[just [(x[0],0)],just [(y[0],1)]].map id\nf [(1,2)] [3]";
    let (script, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(
        types,
        [(
            "f".into(),
            Some(
                "list (int, int) -> list int -> list (opt (array ((int | (int, int)), int)))"
                    .into()
            )
        )]
    );
    assert_eq!(
        script.run(&mut vec![], 128).unwrap(),
        ["[opt::just [((1, 2), 0)], opt::just [(3, 1)]]"]
    );
}

#[test]
fn a_sequence_hole_keeps_the_inferred_scalar_register() {
    let src = r#"my xs:list _=[1,2]
my names:array _=["ab","cd"]
(xs[0]+3,names[1])"#;
    assert_eq!(run(src).0, [r#"(4, "cd")"#]);
    let src = r#"my $a:list _=[1,2]
my old = $a
&a[0]="changed"
(old,$a)"#;
    assert_eq!(run(src).0, ["()", r#"([1, 2], ["changed", 2])"#]);
    let bad = "my xs:list _=1\nxs";
    assert_eq!(
        compile(bad).err().expect(bad).cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn a_partially_applied_append_keeps_the_option_demand_and_the_payload_bound() {
    let head = "my f a x=a+[x]\nmy a:list (opt _)=[just (1,2)]\npub h=f a";
    let lib = Prelude::standard().unwrap();
    let (_, types) = lib.inspect_script(head.into()).unwrap();
    assert_eq!(
        types,
        [(
            "h".into(),
            Some("opt 'a -> list (opt ('a | (int, int)))".into())
        )]
    );
    assert_eq!(
        run(&format!("{head}\nh (just 3)")).0,
        ["[opt::just (1, 2), opt::just 3]"]
    );
    for bad in [
        format!("{head}\nh (3,4)"),
        format!("{}\nh (just 3)", head.replace("opt _", "opt (int,int)")),
        "my f a x=
    my _=a+[x]
    7
my a:array (opt int)=[just 1]
my h=f a
my unused()=h (just (1,2))
1"
        .into(),
    ] {
        assert_eq!(
            compile(&bad).err().expect(&bad).cause,
            Cause::InconsistentTypes,
            "{bad}"
        );
    }
}

#[test]
fn fixed_items_must_agree_even_when_the_first_disagreement_is_a_tag() {
    let lib = Prelude::standard().unwrap();
    let head = "my a:list (opt int)=[just 1]\nmy b:list (int,int)=[(1,2)]";
    for bad in [
        format!("{head}\n[just a,just b]"),
        format!("{head}\nmy f x y=x+y\nmy h=f b\nh a"),
        "my a:list (opt int)=[]\nmy b:list (int,int)=[]\nif true: a else: b".into(),
        "pub f(b:bool)(x:list {k:(int,int),m:int})(y:list {k:(opt int),m:int})=
    my pick z=if b: x else: z
    pick y
0"
        .into(),
        "my x=[nil]+[nil]
my a:list (opt _) = x
my b:list (opt (list int)) = x
my c:list (opt (opt int)) = x
b"
        .into(),
    ] {
        let error = lib.inspect_script(bad.clone().into()).err().expect(&bad);
        assert!(
            matches!(
                error.cause,
                Cause::InconsistentTypes
                    | Cause::Branch(yu_core::recursive::branch::Error::Inconsistent)
            ),
            "{bad}: {error:?}"
        );
    }
    let same = "my a:list (opt int)=[just 1]
my b:list (opt int)=[just 2]
my f x y=x+y
my h=f a
h b";
    assert_eq!(run(same).0, ["[opt::just 1, opt::just 2]"]);
}

#[test]
fn a_loop_packet_keeps_the_selected_option_payload_in_each_iteration() {
    let item = "if i == 2: just i elsif i == 3: just (i,3) else: nil";
    let expected = "[opt::just 2, opt::just (3, 3), opt::nil, opt::just 2]";
    let fold = format!("[2,3,4,2].fold xs (\\a i -> a+[{item}])");
    assert_eq!(run(&format!("my xs:list any=[]\n{fold}")).0, [expected]);
    let update = format!("my $xs:list any=[]\nfor i in [2,3,4,2]:\n    &xs = $xs + [{item}]\n$xs");
    assert_eq!(run(&update).0, ["()", expected]);
    assert!(compile(&format!("my xs:list (opt int)=[]\n{fold}")).is_err());
}

#[test]
fn an_empty_arm_leaves_room_for_a_product_but_a_scalar_occupies_its_slot() {
    for (item, expected) in [
        (
            "if i == 2: nil else: just (i,i)",
            "[opt::nil, opt::just (3, 3), opt::nil]",
        ),
        (
            "if i == 2: just [i] else: just i",
            "[opt::just [2], opt::just 3, opt::just [2]]",
        ),
        (
            "if i == 2: just (just i) else: just (just (i,i))",
            "[opt::just(opt::just 2), opt::just(opt::just (3, 3)), opt::just(opt::just 2)]",
        ),
        (
            "(i, if i == 2: just i else: just (i,i))",
            "[(2, opt::just 2), (3, opt::just (3, 3)), (2, opt::just 2)]",
        ),
    ] {
        let src = format!("my xs:array any=[]\n[2,3,2].fold xs (\\a i -> a+[{item}])");
        assert_eq!(run(&src).0, [expected], "{src}");
    }
}
