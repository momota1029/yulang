//! Only list int has the standard list Eq dictionary.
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
fn only_int_lists_satisfy_the_open_requirement_at_use() {
    let lib = Prelude::standard().unwrap();
    for expr in ["x == y", "x.eq y"] {
        let decl = format!("our same x y = {expr}");
        let source = format!("{decl}\nsame [1] [1]");
        check(&source, &[("same", "'a -> 'a -> bool where 'a: Eq")]);
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 128).unwrap(),
            ["true"]
        );
        for args in [r#"["a"] ["a"]"#, "[1.0] [1.0]", "[1] [true]"] {
            let bad = format!("{decl}\nsame {args}");
            let err = lib.compile_script(bad.clone().into()).err().expect(&bad);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{bad}");
        }
    }
}

#[test]
fn fixed_str_centers_keep_the_requirement_until_use() {
    let lib = Prelude::standard().unwrap();
    for expr in ["x == y", "x.eq y"] {
        let decl = format!("our same (x: list str) (y: list str) = {expr}");
        let scheme = compile(&decl).schemes()[0].1.to_string();
        assert!(
            scheme.contains("list str") && scheme.contains(": Eq"),
            "{scheme}"
        );
        let called = format!("{decl}\nsame [\"x\"] [\"x\"]");
        let err = lib
            .compile_script(called.clone().into())
            .err()
            .expect(&called);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{called}");
    }
}
