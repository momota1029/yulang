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
