//! §6.2. List and option equality use the actual element dictionary.
use super::*;

#[test]
fn comparison_is_independent_of_chunk_boundaries() {
    for (source, result) in [
        ("[1] == [1]", "true"),
        ("[1].eq [1]", "true"),
        ("[1, 2].eq [2, 1]", "false"),
        ("([1] + [2, 3]) == ([1, 2] + [3])", "true"),
        ("[1, 2] == [1]", "false"),
        ("[] == [1]", "false"),
    ] {
        assert_eq!(
            compile(source).run(&mut Vec::new(), 128).unwrap(),
            [result],
            "{source}"
        );
    }
}

#[test]
fn annotated_int_centers_discharge_the_dictionary() {
    for expr in ["x == y", "x.eq y"] {
        let source = format!(
            "our same (x: list int) (y: list int) = {expr}\nsame [1] [1]\nsame [1] [2]\nsame [] []"
        );
        check(&source, &[("same", "list int -> list int -> bool")]);
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 128).unwrap(),
            ["true", "false", "true"]
        );
    }
}

#[test]
fn the_open_requirement_is_checked_at_each_use() {
    let lib = Prelude::standard().unwrap();
    for expr in ["x == y", "x.eq y"] {
        let decl = format!("our same x y = {expr}");
        let source = format!("{decl}\nsame [1] [1]");
        check(&source, &[("same", "'a -> 'a -> bool where 'a: Eq")]);
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 128).unwrap(),
            ["true"]
        );
        for args in [
            r#"["a"] ["a"]"#,
            "[1.0] [1.0]",
            "[true] [true]",
            "[just 1,nil] [just 1,nil]",
        ] {
            let good = format!("{decl}\nsame {args}");
            assert_eq!(
                compile(&good).run(&mut Vec::new(), 128).unwrap(),
                ["true"],
                "{good}"
            );
        }
        for args in ["[()] [()]", "[1] [true]", r#"["a"] [true]"#] {
            let bad = format!("{decl}\nsame {args}");
            let err = lib.compile_script(bad.clone().into()).err().expect(&bad);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{bad}");
        }
    }
}

#[test]
fn closed_centers_discharge_only_real_instances() {
    for expr in ["x == y", "x.eq y"] {
        let decl = format!("our same (x: list str) (y: list str) = {expr}");
        check(&decl, &[("same", "list str -> list str -> bool")]);
        let called = format!("{decl}\nsame [\"x\"] [\"x\"]\nsame [] []\nsame [\"x\"] [\"y\"]");
        assert_eq!(
            compile(&called).run(&mut Vec::new(), 128).unwrap(),
            ["true", "true", "false"]
        );
    }
}

#[test]
fn nested_open_premises_reach_the_actual_argument() {
    for body in ["x == y", "x.eq y"] {
        for (ty, calls) in [
            ("opt 'a", "same (just 2) nil\nsame (just true) (just true)"),
            ("list 'a", "same [1] []\nsame [\"x\"] [\"x\"]"),
            (
                "list (opt 'a)",
                "same [nil] [just 1]\nsame [just \"a\"] [just \"a\"]",
            ),
            (
                "opt (list 'a)",
                "same nil (just [1])\nsame (just [false]) (just [false])",
            ),
        ] {
            let source = format!("our same (x:{ty}) (y:{ty}) = {body}\n{calls}");
            check(
                &source,
                &[("same", &format!("{ty} -> {ty} -> bool where 'a: Eq"))],
            );
            assert_eq!(
                compile(&source).run(&mut Vec::new(), 128).unwrap(),
                ["false", "true"],
                "{source}"
            );
        }
    }
}

#[test]
fn empty_comparisons_need_a_witness_for_the_dictionary() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "[] == []",
        "nil == nil",
        "[nil].eq [nil]",
        "just [] == just []",
        "my a = [nil]\na == a",
        "my a = []\na == []",
    ] {
        let err = lib.compile_script(src.into()).err().expect(src);
        assert_eq!(err.cause, Cause::Ambiguous("Eq".into()), "{src}");
    }
    let src = "my empty:list (opt int) = []\nmy none:opt str = nil\nempty == []\nnone.eq nil\n[nil] == [none]";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["true", "true", "true"]
    );
}

#[test]
fn stored_joins_retain_the_witness_through_projection_and_aliasing() {
    let source = "my a = [just [],just [1]]
my b = a
a == b
b == [just [1],just []]
a[0] == a[1]
a[1].eq (just [1])
my xs = [just [1,2],nil,just []]
xs == xs";
    assert_eq!(
        compile(source).run(&mut Vec::new(), 512).unwrap(),
        ["true", "false", "false", "true", "true"]
    );
}

#[test]
fn a_known_empty_payload_does_not_require_a_synthetic_element() {
    let source = "my absent = [nil]+[nil]
absent == [just [1],nil]
[just [],just [1]].eq absent
my empty = []+[]
empty == [just 1]";
    assert_eq!(
        compile(source).run(&mut Vec::new(), 128).unwrap(),
        ["false", "false", "false"]
    );
}

#[test]
fn an_annotation_can_supply_the_layout_of_a_provably_empty_payload() {
    let source = "my xs:list (opt (list int)) = [nil]+[nil]
my ys:list (list int) = []+[]
my zs:list (opt (opt str)) = [nil]+[nil]
xs == [nil,nil]
xs.eq [just [],nil]
ys == []
zs == [nil,nil]
zs == [nil,just nil]";
    assert_eq!(
        compile(source).run(&mut Vec::new(), 256).unwrap(),
        ["true", "false", "true", "true", "false"]
    );
}

#[test]
fn a_weak_empty_center_has_one_dictionary_across_shapes_and_uses() {
    let lib = Prelude::standard().unwrap();
    for seed in ["[nil]", "[nil]+[nil]"] {
        for rhs in ["[just 1]", "[just (just 1)]", "[just [true]]"] {
            for uses in [
                format!("(x == [just [1]], y.eq {rhs})"),
                format!("x == [just [1]]\ny == {rhs}"),
                format!("{rhs} == x\ny.eq [just [1]]"),
            ] {
                let bad = format!("my x = {seed}\nmy y = x\n{uses}");
                assert!(lib.compile_script(bad.clone().into()).is_err(), "{bad}");
            }
        }
    }
    for bad in [
        "my x = []+[]\n(x == [[1]], x == [1])",
        "my x = []+[]\nx == [just 1]\nx == [[1]]",
        "my x = [nil]+[nil]\nmy a:list (opt (list int)) = x\nmy b:list (opt int) = x\nb",
        "my x = [nil]+[nil]\nmy a:list (opt (list int)) = x\nmy b:list (opt (opt int)) = x\nb",
    ] {
        assert!(lib.compile_script(bad.into()).is_err(), "{bad}");
    }
    // §4.7. A bare empty is still independently instantiated per use.
    let source = "my x = []\n(x == [[1]],x.eq [1],x == [just 1])";
    assert_eq!(
        compile(source).run(&mut Vec::new(), 128).unwrap(),
        ["(false, false, false)"]
    );
}

#[test]
fn an_equality_demand_reaches_the_weak_item_of_a_derived_field() {
    let lib = Prelude::standard().unwrap();
    for value in ["1", "(just 1)"] {
        for uses in ["(x == y,x == z)", "x == y\nx.eq z"] {
            let source = format!(
                "struct cell 'a {{v:list 'a}} derives Eq
my a = []+[]
my x = cell {{v:a}}
my y = cell {{v:[[1]]}}
my z = cell {{v:[{value}]}}
{uses}"
            );
            assert!(
                lib.compile_script(source.clone().into()).is_err(),
                "{source}"
            );
        }
    }
    // In the absence of Eq or an annotation the lower bounds can
    // still form a union. Neither concatenation requires a dictionary.
    let source = "my x = [nil]
my a = x + [just [1]]
my b = x + [just 2]
(a,b)";
    assert_eq!(
        compile(source).run(&mut Vec::new(), 128).unwrap(),
        ["([opt::nil, opt::just [1]], [opt::nil, opt::just 2])"]
    );
}

#[test]
fn optional_columns_compare_the_partitions_before_the_payloads() {
    let source = r#"my a = ["","1","2"].map: \s -> s.to_int
a == [nil,just 1,just 2]
a.eq [just 1,nil,just 2]
[[1],[2,3]] == [[1,2],[3]]
[just [1],nil,just []] == [just [1],nil,just []]
[just [],just [2]] == [just [2],just []]
my b:list (opt (list int)) = [nil]
b == [just []]
b == [nil]
my c = [just true,nil,just false]
c[0] == c[2]
c[0].eq (just true)"#;
    assert_eq!(
        compile(source).run(&mut Vec::new(), 512).unwrap(),
        [
            "true", "false", "false", "true", "false", "false", "true", "false", "true"
        ]
    );
}

#[test]
fn scalar_lists_follow_the_same_domain_as_their_items() {
    let source = r#"my nan = 0.0/0.0
my xs = [nan]
xs == xs
just nan == just nan
[-0.0] == [0.0]
[1/2,2] == [0.5,2.0]
[123456789012345678901234567890,1] == ([123456789012345678901234567890]+[1])
["α","β"] == (["α"] + ["β"])
[true,false] == [false,true]"#;
    assert_eq!(
        compile(source).run(&mut Vec::new(), 128).unwrap(),
        ["false", "false", "true", "true", "true", "true", "false"]
    );
}

#[test]
fn incompatible_fixed_centers_and_unrelated_constructors_are_rejected() {
    let lib = Prelude::standard().unwrap();
    for bad in [
        "my a:list int = [1]\nmy b:list float = [1]\na == b",
        "my a:list int = [1]\n[1.0] == a",
        "my a:list int = [1]\na.eq [1.0]",
        "struct raw {x:int}\nmy a:opt raw = nil\na == nil",
        "struct raw {x:int}\nmy a:list raw = []\na == []",
        "enum e:\n    nil\n    just int\n[e::just 1] == [e::just 1]",
        "my f x = x\n[f] == [f]",
        "[just [1]] == [just [\"x\"]]",
    ] {
        assert!(lib.compile_script(bad.into()).is_err(), "{bad}");
    }
}

#[test]
fn an_equality_operand_does_not_require_its_other_consumers_to_support_eq() {
    for (alt, annotation, ty, result) in [
        ("[3]", "", "int -> array (int | array int)", "([2], [[3]])"),
        ("[n]", "", "int -> array (int | array int)", "([2], [[1]])"),
        (
            "just n",
            ":list any",
            "int -> list any",
            "([2], [opt::just 1])",
        ),
    ] {
        let src =
            format!("pub select (n:int){annotation}=[if n==2: n else: {alt}]\n(select 2,select 1)");
        check(&src, &[("select", ty)]);
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            [result],
            "{src}"
        );
    }
}

#[test]
fn a_projection_supplies_every_branch_to_the_equality_operand() {
    let lib = Prelude::standard().unwrap();
    for access in ["a[0]", "r.x"] {
        let bad = format!(
            "pub h (b:bool) (n:int)=
    my x=if b: n else: [3]
    my a=[x]
    my r={{x:x,}}
    {access} == {access}
42"
        );
        let err = lib.inspect_script(bad.clone().into()).err().expect(&bad);
        assert!(
            matches!(err.cause, Cause::InconsistentTypes),
            "{bad}: {err:?}"
        );
        assert!(lib.compile_script(bad.clone().into()).is_err(), "{bad}");
    }
}

#[test]
fn a_mixed_receiver_needs_a_single_dictionary_even_before_the_first_call() {
    let lib = Prelude::standard().unwrap();
    for (alt, cmp) in [
        ("[n]", "x == x"),
        ("[n]", "x == [n]"),
        ("[n]", "[x][0] == n"),
        ("just n", "x.eq x"),
        ("(n,n)", "r.x == r.x"),
        ("{a:n,}", "same x"),
    ] {
        let bad = format!(
            "pub h (b:bool) (n:int)=
    my x=if b: n else: {alt}
    my r={{x:x,}}
    my same y=y==y
    {cmp}
42"
        );
        let error = lib.inspect_script(bad.clone().into()).err().expect(&bad);
        assert!(
            matches!(error.cause, Cause::InconsistentTypes),
            "{bad}: {error:?}"
        );
        assert!(lib.compile_script(bad.clone().into()).is_err(), "{bad}");
    }
}

#[test]
fn a_neighboring_field_can_still_be_compared() {
    let src = "pub h (b:bool) (n:int)=
    my x=if b: n else: [n]
    my r={x:x,n:n,ys:[n]}
    r.ys[0] == r.n
(h true 2,h false 3)";
    check(src, &[("h", "bool -> int -> bool")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["(true, true)"]
    );
}
