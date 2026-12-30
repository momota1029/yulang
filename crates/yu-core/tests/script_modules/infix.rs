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
fn an_infix_without_a_keyword_can_be_imported_but_a_private_one_cannot() {
    let dir = std::env::temp_dir().join(format!("yu-infix-default-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let file = dir.join("main.yu");
    let lib = Prelude::standard().unwrap();
    for (keyword, visible) in [("", true), ("our ", true), ("pub ", true), ("my ", false)] {
        let ops = format!(r"{keyword}infix (~) 2.0.0 2.0.1 = \a -> \b -> (a,b)");
        fs::write(dir.join("ops.yu"), ops).unwrap();
        for import in ["(~)", "*"] {
            let src = format!("use mod ops::{import}\n(1 ~ 2 * 3)");
            let script = lib.compile_at(src.into(), Some(&file), false);
            assert_eq!(script.is_ok(), visible, "{keyword}{import}");
            if let Ok(script) = script {
                assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["(1, 6)"]);
            }
        }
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
fn a_nullfix_header_binds_the_operator_without_splitting_longer_names() {
    // §1.5. Keep the operator in the header. The two names are
    // ordinary literal bindings, which §2.1 allows below their uses.
    let src = "nullfix (if) = n\nmy x = if?\nmy n = 2\nmy if? = 3\nx";
    assert_eq!(run(src), ["3"]);
    assert_eq!(
        run("nullfix (猫) = 2\nmy 猫? = 8\nmy 猫! = 4\nmy 猫子 = 3\n(猫, 猫?, 猫!, 猫子)"),
        ["(2, 8, 4, 3)"]
    );
    assert_eq!(run("nullfix (%%) = 41\n%% + 1"), ["42"]);
    let src = "nullfix (once) = not_found\n7";
    let err = compile(src).err().unwrap();
    assert_eq!(err.cause, Cause::Unknown("not_found".into()));
    assert_eq!(src[err.range].trim(), "not_found");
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
fn like_borrows_both_binding_powers_without_copying_laziness() {
    let src = r#"my infix (minus) like (assert_eq) = \x -> \y -> x - y
my lazy infix (keep) like (+) = \x -> \y -> x()
30 minus 3 + 4 minus 2
10 keep (builtin::abort "skipped") + 32"#;
    assert_eq!(run(src), ["21", "42"]);
}

#[test]
fn like_chains_resolve_forward_and_point_at_the_edge_that_closes_a_cycle() {
    let src = r"my infix (subtract) like (tier) = \a -> \b -> a - b
my infix (tier) like (level) = \a -> \b -> a
my infix (level) 5.1 5 = \a -> \b -> b
my like = 10 subtract 4 subtract 1
like";
    assert_eq!(run(src), ["7"]);
    let cycle = src.replace("5.1 5", "like (tier)");
    let err = compile(&cycle).err().unwrap();
    assert_eq!(err.cause, Cause::CyclicInfixReference("tier".into()));
    assert_eq!(err.range.start, cycle.rfind("tier").unwrap());
    assert_eq!(&cycle[err.range], "tier");
}

#[test]
fn like_keeps_module_load_errors_at_the_import_that_failed() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("a.yu");
    let child = dir.path().join("b.yu");
    let lib = Prelude::standard().unwrap();
    let load = |src: &str| {
        lib.compile_at(src.into(), Some(&entry), false)
            .err()
            .unwrap()
    };
    let absent = r"my infix (p) like (tier) = \x -> \y -> x
use mod b::base as tier";
    let err = load(absent);
    assert!(
        matches!(err.cause, Cause::ModuleLoad(ref problem) if matches!(**problem, ModuleError::Missing(..)))
    );
    assert_eq!(absent[err.range].trim(), "use mod b::base as tier");

    let a = "pub infix (aop) like (+) = \\x -> \\y -> x\nuse mod b::bop";
    let b = "pub infix (bop) like (+) = \\x -> \\y -> x\nuse mod a::aop";
    fs::write(&entry, a).unwrap();
    fs::write(&child, b).unwrap();
    let err = load(a);
    assert_eq!(
        err.cause,
        Cause::ModuleLoad(Box::new(ModuleError::Cycle(entry)))
    );
    assert_eq!(err.source.as_deref(), Some(child.as_path()));
    assert_eq!(b[err.range].trim(), "use mod a::aop");
}

#[test]
fn an_aliased_infix_resolves_like_in_its_defining_file() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.yu");
    fs::write(
        dir.path().join("levels.yu"),
        r"pub infix (base) 3.0.0 3.0.1 = \x -> \y -> x - y",
    )
    .unwrap();
    let lib = Prelude::standard().unwrap();
    let src = "use mod ops::combine as plus\n(2 * 10 plus 2 * 3)";
    for (header, expected) in [
        (r"my infix (tier) 7.0.0 7.0.1 = \x -> \y -> x - y", "72"),
        ("use mod levels::base as tier", "26"),
    ] {
        fs::write(
            dir.path().join("ops.yu"),
            format!("{header}\npub infix (combine) like (tier) = \\x -> \\y -> x + y"),
        )
        .unwrap();
        let script = lib.compile_at(src.into(), Some(&entry), false).unwrap();
        let actual = script.run(&mut Vec::new(), 128).unwrap();
        assert_eq!(actual, [expected], "{header}");
    }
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
    let borrowed = format!("my infix (plus) like (~) = \\x -> \\y -> x + y\n{both}\n(42)");
    let error = load(&borrowed).err().unwrap();
    assert_eq!(error.cause, Cause::Ambiguous("~".to_owned()));
    assert_eq!(&borrowed[error.range], "~");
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
