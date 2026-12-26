//! Infix syntax and the binding it denotes must travel together.
use super::*;

const OPS: &str = r#"pub infix (within) 4.0.0 4.0.1 = \a -> \b -> distance a b
pub infix (matches) 3.0.0 3.0.1 = \x -> \p -> p x
pub infix (~) 2.0.0 2.0.1 = \a -> \b -> (a,b)
pub lazy infix (keep) 1.0.0 1.0.1 = \x -> \y -> x()
my distance a b = \n -> not (n > a + b or n < a - b)
"#;

#[test]
fn selected_operators_use_their_defining_scope_and_fixity() {
    let dir = std::env::temp_dir().join(format!("yu-infix-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let file = dir.join("main.yu");
    fs::write(dir.join("ops.yu"), OPS).unwrap();
    let lib = Prelude::standard().unwrap();
    let load = |s: &str| lib.inspect_at(s.into(), Some(&file));
    for (src, expected) in [
        (
            "use mod ops::{within, matches}\nmy distance=0\nmy ok=10 within 2\n12 matches ok\n13 matches ok",
            vec!["true", "false"],
        ),
        (
            "mod ops;\nuse ops::*\n(12 matches 10 within 2)",
            vec!["true"],
        ),
        ("use mod ops::(~)\n(1 ~ 2 * 3)", vec!["(1, 6)"]),
        (
            "use mod ops::{(~), matches, within as near}\n(1 ~ 12 matches 10 near 2)",
            vec!["(1, true)"],
        ),
        (
            "mod ops;\nuse ops::keep\n(42 keep (builtin::abort \"skipped\"))",
            vec!["42"],
        ),
    ] {
        let (script, _) = load(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
        assert_eq!(script.run(&mut Vec::new(), 256).unwrap(), expected, "{src}");
    }
    for src in [
        "mod ops;\n(1 ~ 2)",
        "use mod ops::* without (~)\n(1 ~ 2)",
        "use mod ops::matches\n(10 within 2)",
        "use mod ops::within as near\n(10 within 2)",
    ] {
        assert!(load(src).is_err(), "{src}");
    }
}

#[test]
fn unhandled_operations_keep_the_calling_file_and_the_most_specific_site() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.yu");
    let child = dir.path().join("caller.yu");
    fs::write(
        dir.path().join("ops.yu"),
        format!(
            r"pub lazy infix (read) 1.0.0 1.0.1 = \x -> \y -> query::get()
{OPS}
act query:
    our get: () -> int"
        ),
    )
    .unwrap();
    let lib = Prelude::standard().unwrap();
    for (expr, site) in [("1 read 2", "read"), ("{ask::get(); 1} keep 2", "ask")] {
        let caller = format!("use mod ops::*\nact ask:\n    our get: () -> int\nmy v = {expr}");
        fs::write(&child, &caller).unwrap();
        let src = "mod caller;";
        let error = lib
            .compile_at(src.into(), Some(&entry), false)
            .err()
            .unwrap();
        assert!(matches!(error.cause, Cause::Unhandled(_)), "{error:?}");
        assert_eq!(error.source.as_deref(), Some(child.as_path()));
        assert_eq!(caller[error.range.clone()].trim(), site);
        assert!(error.excerpt(src).unwrap().contains(expr));
    }
}

#[test]
fn local_infix_is_an_ordinary_curried_binding() {
    let src = r#"pub infix (plus) 4.0.0 4.0.1 = \a -> \b -> a + b
my unused x = x
my used x = x + 1
1 plus (used 40)"#;
    assert_eq!(run(src), ["42"]);
}

#[test]
fn opened_infix_ambiguity_is_local_to_the_use() {
    let dir = std::env::temp_dir().join(format!("yu-infix-globs-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let file = dir.join("main.yu");
    fs::write(
        dir.join("a.yu"),
        r"pub infix (~) 3.0.0 3.0.1 = \a -> \b -> a + b",
    )
    .unwrap();
    fs::write(
        dir.join("b.yu"),
        r"our infix (~) 7.0.0 7.0.1 = \a -> \b -> a - b",
    )
    .unwrap();
    let lib = Prelude::standard().unwrap();
    let load = |s: &str| lib.compile_at(s.into(), Some(&file), false);
    let both = "use mod a::*\nuse mod b::*";
    load(&format!("{both}\n(42)")).unwrap();
    let error = load(&format!("{both}\n(10 ~ 2 * 3)")).err().unwrap();
    assert_eq!(error.cause, Cause::Ambiguous("~".to_owned()));
    for (source, expected) in [("a", "16"), ("b", "24")] {
        let script = load(&format!("{both}\nuse {source}::(~)\n(10 ~ 2 * 3)")).unwrap();
        assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), [expected]);
    }
}

#[test]
fn the_operator_is_not_a_reference_or_a_cell() {
    for op in ["&&", "$+", "∈"] {
        let src = format!("pub infix ({op}) 3.0.0 3.0.1 = \\a -> \\b -> a + b\n1 {op} 41");
        assert_eq!(run(&src), ["42"]);
    }
}
