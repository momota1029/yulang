#![cfg(feature = "syntax")]
//! Yulang2 run inputs share the file compiler and execution options.
use std::{
    io::Write,
    process::{Command, Output, Stdio},
};

#[test]
fn legacy_command_shares_the_yuami_cli() {
    for args in [&["--help"][..], &["-e", "say: 6 * 7"]] {
        let current = cli(args);
        let legacy = Command::new(env!("CARGO_BIN_EXE_yulang"))
            .args(args)
            .output()
            .unwrap();
        assert!(current.status.success() && legacy.status.success());
        assert_eq!(current.stdout, legacy.stdout);
        assert_eq!(current.stderr, legacy.stderr);
    }
}

fn cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_yuami"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn help_lists_publishers_and_accepts_a_closed_reader() {
    let out = cli(&["--help"]);
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(text.contains("yuami web") && text.contains("yuami paper"));
    let (reader, writer) = std::io::pipe().unwrap();
    drop(reader);
    let out = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .arg("--help")
        .stdout(writer)
        .output()
        .unwrap();
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
}

#[test]
fn list_rest_annotations_require_the_original_invariant_element_type() {
    let source = include_str!("fixtures/list-rest-annotations.yu");
    let expected = b"[3, 4, 5]\n[]\n[4, 5]\n(3, [4], 5)\n(3, [], 5)\n(0, [], 0)\n(0, [], 0)\n(3, [4, 5], [3, 4, 5])\n[4, 5]\n7\n7\n";
    let valid = cli(&["run", "-e", source]);
    assert!(valid.status.success(), "{valid:?}");
    assert_eq!(valid.stdout, expected);
    assert!(valid.stderr.is_empty());
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("list-rest.yu");
    std::fs::write(&path, source).unwrap();
    let checked = cli(&["check", "--types-full", path.to_str().unwrap()]);
    assert!(checked.status.success(), "{checked:?}");
    assert_eq!(checked.stdout, b"whole: list int -> list int\ngrouped: list int -> list int\nmiddle: list int -> (int, list int, int)\naliased: list int -> (int, list int, list int)\nguarded: list int -> [out] int\n");
    assert!(checked.stderr.is_empty());
    let ordinary = cli(&[path.to_str().unwrap()]);
    assert!(ordinary.status.success(), "{ordinary:?}");
    assert_eq!(ordinary.stdout, expected);
    assert!(ordinary.stderr.is_empty());
    for (source, cause) in [
        (
            "pub f(xs:list int)=case xs: [..rs:list float]->rs\nsay 3",
            "InconsistentTypes",
        ),
        (
            "pub f(xs:list int)=case xs: [..rs:list float]->rs\nsay: f []",
            "InconsistentTypes",
        ),
        (
            "pub f(xs:list int)=case xs: _->0,[x,..rs:list str]->1\nsay 3",
            "InconsistentTypes",
        ),
        (
            "pub f(xs:list int)=case xs: [..rs:list int] if true->rs\nsay 3",
            "NonExhaustiveCase",
        ),
    ] {
        let out = cli(&["run", "-e", source]);
        assert!(
            !out.status.success() && out.stdout.is_empty(),
            "{source}: {out:?}"
        );
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(cause),
            "{source}: {out:?}"
        );
    }
}

#[test]
fn ordinary_list_alternative_bindings_are_not_read_on_total_miss() {
    let source = include_str!("fixtures/ordinary-list-alternative-bindings.yu");
    let out = cli(&["run", "--print-roots", "-e", source]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"[3]\n[3]\n[]\n[]\n[4, 5]\n7\n7\n(3, [4])\n(3, [4])\n(3, [4])\n(9, [])\n(9, [])\nrun roots [(), (), (), (), (), (), (), (), (), (), ()]\n");
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("ordinary-list.yu");
    std::fs::write(&path, source).unwrap();
    let checked = cli(&["check", "--types-full", path.to_str().unwrap()]);
    assert!(checked.status.success(), "{checked:?}");
    assert_eq!(checked.stdout, b"trim: list int -> list int\nguarded: list int -> [out] int\nwidths: list int -> (int, list int)\n");
    assert!(checked.stderr.is_empty(), "{checked:?}");
    let ordinary = cli(&[path.to_str().unwrap()]);
    assert!(ordinary.status.success(), "{ordinary:?}");
    assert_eq!(
        ordinary.stdout,
        b"[3]\n[3]\n[]\n[]\n[4, 5]\n7\n7\n(3, [4])\n(3, [4])\n(3, [4])\n(9, [])\n(9, [])\n"
    );
    assert!(ordinary.stderr.is_empty(), "{ordinary:?}");
}

#[test]
fn directly_tagged_nested_positional_payloads() {
    let source = include_str!("fixtures/tagged-nested-tuple.yu");
    let output = cli(&["run", "-e", source]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"41\n41.0\n41\n41\n43\n43.0\n");
}

#[test]
fn covariant_product_choices_keep_all_results_and_reject_dormant_bad_uses() {
    let source = include_str!("fixtures/fixed-product-join.yu");
    let out = cli(&["run", "--print-roots", "-e", source]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"3\n0\n4\n0\nrun roots [((1,), (1, 2), (1, 2), (1,), (1,), (1, 2), (3,), (0, 1), (4,), (-1, 0), (1,), (1, 2))]\n");
    for source in [
        "our f b=if b: (1,) else:(1,2)\nour g b={my x:(int,int)=f b;2}\nsay 3",
        "our f b=if b: (1,) else:(1,2)\nour g(b:bool):(int,int)=f b\nsay 3",
    ] {
        let out = cli(&["run", "-e", source]);
        assert!(!out.status.success(), "{source}: {out:?}");
        assert!(out.stdout.is_empty(), "{source}: {out:?}");
    }
}

#[test]
fn a_missing_joined_tuple_position_is_checked_before_execution() {
    let source = include_str!("fixtures/missing-joined-position.yu");
    let lowering = "compile error [yulang.lowering]: source has lowering errors";
    let detail = "type shape `tuple with 1 positional field` is not compatible with required shape `tuple field .1`";
    let check = |arguments: &[&str], diagnostic: &str| {
        let out = cli(arguments);
        assert!(!out.status.success(), "{out:?}");
        assert!(out.stdout.is_empty(), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(diagnostic)
                && String::from_utf8_lossy(&out.stderr).contains(detail),
            "{out:?}"
        );
        if arguments[0] == "run" {
            assert!(
                String::from_utf8_lossy(&out.stderr)
                    .contains("run `yuami check` to see source ranges")
            );
        }
    };
    let start = source.find(".1").unwrap();
    check(&["run", "-e", source], lowering);

    let root = tempfile::tempdir().unwrap();
    let direct = root.path().join("direct.yu");
    std::fs::write(&direct, source).unwrap();
    let issue = format!("direct.yu:{start}..{}: InconsistentTypes", start + 2);
    check(&["check", direct.to_str().unwrap()], &issue);
    std::fs::write(
        root.path().join("producer.yu"),
        "our f b=if b: (1,) else: (1,2)\n",
    )
    .unwrap();
    let path = root.path().join("main.yu");
    let entry = "use mod producer::*\nour g b=(f b).1\nsay 3";
    std::fs::write(&path, entry).unwrap();
    let path = path.to_str().unwrap();
    let start = entry.find(".1").unwrap();
    let issue = format!("main.yu:{start}..{}: InconsistentTypes", start + 2);
    check(&["check", path], &issue);
    check(&["run", path], lowering);
}

#[test]
fn a_branch_transports_a_closure_list_without_calling_it() {
    let source = include_str!("fixtures/closure-list-choice.yu");
    let output = cli(&["run", "--print-roots", "-e", source]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        output.stdout,
        b"41\n0\nrun roots [([<closure>], 1, 1, [<closure>], [<closure>], 1, [<closure>], 1)]\n"
    );
}

#[test]
fn unknown_compound_arrow_endpoint_names_are_checked_before_output() {
    for source in [
        "our f(g: (missing,int)->int): int = 1\nsay 3",
        "our f(g: int->{x:missing}): int = 1\nsay 3",
        "our f(g: int->list (int,missing)): int = 1\nsay 3",
    ] {
        let start = source.find("missing").unwrap();
        let diagnostic = format!("<eval>.yu:{start}..{}: Unknown(\"missing\")", start + 7);
        let output = cli(&["run", "-e", source]);
        assert!(!output.status.success(), "{source}: {output:?}");
        assert!(output.stdout.is_empty(), "{source}: {output:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(&diagnostic),
            "{source}: {output:?}"
        );

        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("direct.yu");
        std::fs::write(&path, source).unwrap();
        let output = cli(&["check", path.to_str().unwrap()]);
        let diagnostic = diagnostic.replace("<eval>.yu", "direct.yu");
        assert!(!output.status.success(), "{source}: {output:?}");
        assert!(output.stdout.is_empty(), "{source}: {output:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(&diagnostic),
            "{source}: {output:?}"
        );
    }
}

#[test]
fn missing_declared_operation_is_checked_before_output() {
    let prefix = "act ask:\n    our get: () -> int\n";
    for (header, tail) in [
        ("our f()=ask::missing()", "say 1"),
        ("our f(): [ask] int=ask::missing()", "say 1"),
        ("our f()=ask::missing()", "say: f()"),
    ] {
        let source = format!("{prefix}{header}\n{tail}");
        let start = source.find("ask::missing").unwrap();
        let diagnostic = format!("<eval>.yu:{start}..{}: Unknown(\"missing\")", start + 3);
        let out = cli(&["run", "-e", &source]);
        assert!(!out.status.success(), "{source}: {out:?}");
        assert!(out.stdout.is_empty(), "{source}: {out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(&diagnostic),
            "{source}: {out:?}"
        );

        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("direct.yu");
        std::fs::write(&path, source).unwrap();
        let file = path.to_str().unwrap();
        let diagnostic = diagnostic.replace("<eval>.yu", "direct.yu");
        for args in [&["check", file][..], &["check", "--types-full", file]] {
            let out = cli(args);
            assert!(!out.status.success(), "{out:?}");
            assert!(out.stdout.is_empty(), "{out:?}");
            assert!(
                String::from_utf8_lossy(&out.stderr).contains(&diagnostic),
                "{out:?}"
            );
        }
    }

    let valid = format!("{prefix}our f()=ask::get()\nsay 1");
    for source in [valid.as_str(), "our f()=out::write \"x\"\nsay 1"] {
        let out = cli(&["run", "-e", source]);
        assert!(out.status.success(), "{source}: {out:?}");
        assert_eq!(out.stdout, b"1\n");
    }
    let invalid = valid.replace("get()", "get 4");
    let out = cli(&["run", "-e", &invalid]);
    assert!(!out.status.success(), "{out:?}");
    assert!(out.stdout.is_empty(), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("InconsistentTypes"));
}

#[test]
fn missing_enum_constructors_are_checked_before_output() {
    for (header, name, first_tail) in [
        ("enum e:\n    c\n", "e", "::missing"),
        ("mod o:\n    our enum e:\n        c\n", "o::e", "::e"),
        (
            "mod o:\n    our enum e:\n        c\nuse o::e as k\n",
            "k",
            "::missing",
        ),
    ] {
        for tail in ["say 1", "say: f()"] {
            let source = format!("{header}our f()={name}::missing()\n{tail}");
            let start = source.rfind(&format!("{name}::missing")).unwrap()
                + name.find("::").unwrap_or(name.len());
            let diagnostic = format!(
                "<eval>.yu:{start}..{}: Unknown(\"missing\")",
                start + first_tail.len()
            );
            let out = cli(&["run", "-e", &source]);
            assert!(!out.status.success(), "{source}: {out:?}");
            assert!(out.stdout.is_empty(), "{source}: {out:?}");
            assert!(
                String::from_utf8_lossy(&out.stderr).contains(&diagnostic),
                "{out:?}"
            );
            let root = tempfile::tempdir().unwrap();
            let path = root.path().join("direct.yu");
            std::fs::write(&path, source).unwrap();
            let out = cli(&["check", "--types-full", path.to_str().unwrap()]);
            assert!(!out.status.success(), "{out:?}");
            assert!(out.stdout.is_empty(), "{out:?}");
            assert!(
                String::from_utf8_lossy(&out.stderr)
                    .contains(&diagnostic.replace("<eval>.yu", "direct.yu")),
                "{out:?}"
            );
        }
    }

    for source in [
        "enum e:\n    c\nour f()=case e::c: e::c -> 7\nsay: f()",
        "enum e:\n    c\nmod e:\n    our missing()=7\nour f()=e::missing()\nsay: f()",
        "our f()=case result::ok 7: result::ok n -> n, result::err _ -> 0\nsay: f()",
        "enum e:\n    c\ntype te=e\nour f(x:te):int=case x: e::c -> 7\nsay: f e::c",
    ] {
        let out = cli(&["run", "-e", source]);
        assert!(out.status.success(), "{source}: {out:?}");
        assert_eq!(out.stdout, b"7\n", "{source}");
    }
    let out = cli(&["run", "-e", "enum e:\n    c\ntype te=e\nsay te::c"]);
    assert!(!out.status.success(), "{out:?}");
    assert!(out.stdout.is_empty(), "{out:?}");
}

#[test]
fn enum_missing_members_preserve_higher_priority_runtime_members() {
    for (header, called, expected) in [
        (
            "error bad:\n    x\nmod child:\n    enum bad:\n        c\n    our f()=bad::wrap: 7",
            "say: case child::f():\n    result::ok n -> n\n    result::err _ -> 0",
            "7\n",
        ),
        (
            "enum result:\n    c\nour f()=result::ok 7",
            "say: f()",
            "ok 7\n",
        ),
        (
            "act e:\n    our get: () -> int\n    our seven() = 7\nmod child:\n    enum e:\n        c\n    our f()=e::seven()",
            "say: child::f()",
            "7\n",
        ),
    ] {
        for (tail, expected) in [(called, expected), ("say 1", "1\n")] {
            let source = format!("{header}\n{tail}");
            let out = cli(&["run", "-e", &source]);
            assert!(out.status.success(), "{source}: {out:?}");
            assert_eq!(out.stdout, expected.as_bytes(), "{source}");
            let root = tempfile::tempdir().unwrap();
            let path = root.path().join("direct.yu");
            std::fs::write(&path, &source).unwrap();
            let out = cli(&["check", "--types-full", path.to_str().unwrap()]);
            assert!(out.status.success(), "{source}: {out:?}");
            assert!(out.stderr.is_empty(), "{source}: {out:?}");
        }
    }
}

#[test]
fn closed_structure_field_names_are_checked_before_output() {
    for source in [
        "struct s {x:missing}\nsay 1",
        "struct s {x:missing}",
        "struct s (missing)\nsay 1",
        "struct s {x:list missing}\nsay 1",
        "struct s {x:array missing}\nsay 1",
        "struct s {f: () -> missing}\nsay 1",
        "struct s {f: missing -> int}\nsay 1",
        "struct s {f:(missing,int)->int}\nsay 1",
        "type s with:\n    struct self {x:missing}\nsay 1",
        "my missing=7\nstruct s {x:missing}\nsay 1",
        "// 日本語 🦋\nstruct s {x:missing}\nsay 1",
        "mod o:\n    my struct missing {n:int}\nmod p:\n    our struct s {x:missing}\nsay 1",
        "act ask:\n    our get: () -> box\nstruct box {v:int}\nstruct s {x:missing}\nsay 1",
    ] {
        let start = source.rfind("missing").unwrap();
        let diagnostic = format!("<eval>.yu:{start}..{}: Unknown(\"missing\")", start + 7);
        let out = cli(&["run", "-e", source]);
        assert!(!out.status.success(), "{source}: {out:?}");
        assert!(out.stdout.is_empty(), "{source}: {out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(&diagnostic),
            "{source}: {out:?}"
        );
        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("direct.yu");
        std::fs::write(&path, source).unwrap();
        let out = cli(&["check", "--types-full", path.to_str().unwrap()]);
        assert!(!out.status.success(), "{source}: {out:?}");
        assert!(out.stdout.is_empty(), "{source}: {out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr)
                .contains(&diagnostic.replace("<eval>.yu", "direct.yu")),
            "{source}: {out:?}"
        );
    }
}

#[test]
fn closed_structure_field_names_preserve_registered_types() {
    for (source, expected) in [
        ("struct a {x:b}\nstruct b {x:int}\nsay 1", "1\n"),
        ("struct a {x:a}\nsay 1", "1\n"),
        (
            "act ask:\n    our get: () -> box\nstruct box {v:int}\nstruct a {x:b}\nstruct b {x:int}\nsay 1",
            "1\n",
        ),
        (
            "struct s {f: 'a -> 'a}\nmy v=s {f: \\x -> x}\nsay: v.f 7",
            "7\n",
        ),
        (
            "mod p:\n    our struct s {x:t}\n    my struct t {n:int}\nsay 1",
            "1\n",
        ),
        ("use std::text::path::*\nstruct s {p:path}\nsay 1", "1\n"),
        ("type t=int\nstruct s {x:t}\nsay: (s {x:7}).x", "7\n"),
        ("struct s (int)\nsay: (s(7)).0", "7\n"),
        ("struct s {p:math}\nsay 1", "1\n"),
        ("struct s 'a {x:'a}\nsay 1", "1\n"),
    ] {
        let out = cli(&["run", "-e", source]);
        assert!(out.status.success(), "{source}: {out:?}");
        assert_eq!(out.stdout, expected.as_bytes(), "{source}");
    }
}

#[test]
fn a_type_alias_does_not_qualify_a_constructor_in_an_unused_function() {
    let prefix = "enum e:\n    c\ntype te=e\n";
    for source in [
        format!("{prefix}our f()=te::c\nsay 1"),
        format!("{prefix}our f()=te::c\nsay: f()"),
        format!("{prefix}our f():e=te::c\nsay 1"),
        "enum e:\n    c int\ntype te=e\nour f()=te::c 3\nsay 1".into(),
        "type te=int\nour f()=te::c\nsay 1".into(),
        format!("{prefix}our f()=(te::c)\nsay 1"),
        format!("// 日本語 🦋\n{prefix}our f()=te::c\nsay 1"),
    ] {
        let start = source.rfind("te::c").unwrap();
        let diagnostic = format!("<eval>.yu:{start}..{}: Unknown(\"te\")", start + 2);
        let out = cli(&["run", "-e", &source]);
        assert!(!out.status.success(), "{source}: {out:?}");
        assert!(out.stdout.is_empty(), "{source}: {out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(&diagnostic),
            "{source}: {out:?}"
        );
        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("direct.yu");
        std::fs::write(&path, source).unwrap();
        let out = cli(&["check", "--types-full", path.to_str().unwrap()]);
        assert!(!out.status.success(), "{out:?}");
        assert!(out.stdout.is_empty(), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr)
                .contains(&diagnostic.replace("<eval>.yu", "direct.yu")),
            "{out:?}"
        );
    }
}

#[test]
fn a_type_alias_does_not_hide_independent_value_namespaces() {
    for (header, called) in [
        (
            "enum e:\n    c\ntype te=e\nmod te:\n    our c()=7\nour f()=te::c()",
            "say: f()",
        ),
        (
            "type D=int\nrole D 'a:\n    our d: () -> 'a\nimpl D int:\n    our d ()=7\nour f():int=D::d()",
            "say: f()",
        ),
        (
            "error bad:\n    x\nmod child:\n    type bad=int\n    our f()=bad::wrap: 7",
            "say: case child::f():\n    result::ok n -> n\n    result::err _ -> 0",
        ),
    ] {
        for (tail, expected) in [(called, "7\n"), ("say 1", "1\n")] {
            let source = format!("{header}\n{tail}");
            let out = cli(&["run", "-e", &source]);
            assert!(out.status.success(), "{source}: {out:?}");
            assert_eq!(out.stdout, expected.as_bytes(), "{source}");
        }
    }
}

#[test]
fn enum_cast_source_requires_a_declared_type() {
    let source = "enum app_err:\n    path from path_err\n    parse from parse_err";
    let start = source.find("path_err").unwrap();
    let diagnostic = format!("<eval>.yu:{start}..{}: Unknown(\"path_err\")", start + 8);
    let out = cli(&["run", "-e", source]);
    assert!(!out.status.success(), "{out:?}");
    assert!(out.stdout.is_empty(), "{out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains(&diagnostic),
        "{out:?}"
    );
    let valid =
        format!("enum path_err:\n    missing\nenum parse_err:\n    invalid\n{source}\nsay 1");
    let out = cli(&["run", "-e", &valid]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"1\n");
}

#[test]
fn enum_payload_type_names_are_checked_at_declaration() {
    for source in [
        "enum e:\n    c missing\nsay 1",
        "enum e:\n    c list missing\nsay 1",
        "enum e:\n    c {x:missing}\nsay 1",
        "enum e:\n    c int missing\nsay 1",
        "my missing=7\nenum e:\n    c missing\nsay 1",
        "mod o:\n    my missing=7\n    our enum e:\n        c missing\nsay 1",
        "mod o:\n    my struct missing {n:int}\nmod p:\n    our enum e:\n        c missing\nsay 1",
    ] {
        let start = source.rfind("missing").unwrap();
        let diagnostic = format!("<eval>.yu:{start}..{}: Unknown(\"missing\")", start + 7);
        let out = cli(&["run", "-e", source]);
        assert!(!out.status.success(), "{source}: {out:?}");
        assert!(out.stdout.is_empty(), "{source}: {out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(&diagnostic),
            "{out:?}"
        );
        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("direct.yu");
        std::fs::write(&path, source).unwrap();
        let out = cli(&["check", "--types-full", path.to_str().unwrap()]);
        assert!(!out.status.success(), "{source}: {out:?}");
        assert!(out.stdout.is_empty(), "{source}: {out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr)
                .contains(&diagnostic.replace("<eval>.yu", "direct.yu")),
            "{out:?}"
        );
    }

    for (source, expected) in [
        ("enum e:\n    c t\nstruct t {n:int}\nsay 1", "1\n"),
        ("enum e:\n    c e\n    z\nsay 1", "1\n"),
        (
            "mod o:\n    my struct t {n:int}\n    our enum e:\n        c t\nsay 1",
            "1\n",
        ),
        (
            "type t=int\nenum e:\n    c t\nsay: case e::c 7:\n    e::c n -> n",
            "7\n",
        ),
        ("enum e:\n    c {x:int}\nsay 1", "1\n"),
        ("enum e:\n    c int bool\nsay 1", "1\n"),
        ("enum e 'a:\n    c 'a\nsay 1", "1\n"),
    ] {
        let out = cli(&["run", "-e", source]);
        assert!(out.status.success(), "{source}: {out:?}");
        assert_eq!(out.stdout, expected.as_bytes(), "{source}");
    }
}

#[test]
fn positional_pattern_type_names_are_checked_before_output() {
    let good = cli(&[
        "run",
        "-e",
        include_str!("fixtures/positional-type-names.yu"),
    ]);
    assert!(good.status.success(), "{good:?}");
    assert_eq!(good.stdout, b"42\n42\n41\n2\n2\n");
    for source in [
        "our p()={my (_:missing_type,x)=(1,2);x}\nsay 3",
        "our p((_:missing_type,x))=x\nsay 3",
        r"our p=\((_:missing_type,x))->x
say 3",
        "my (u:missing_type,x)=(1,2)\nsay 3",
    ] {
        let result = cli(&["run", "-e", source]);
        assert!(!result.status.success(), "{result:?}");
        assert!(result.stdout.is_empty());
        let start = source.find("missing_type").unwrap();
        let end = start + "missing_type".len();
        assert!(
            String::from_utf8_lossy(&result.stderr).contains(&format!(
                "<eval>.yu:{start}..{end}: Unknown(\"missing_type\")"
            )),
            "{source}: {result:?}"
        );
    }
}

#[test]
fn local_named_function_signatures_are_checked_before_output() {
    let good = cli(&[
        "run",
        "-e",
        include_str!("fixtures/local-function-type-names.yu"),
    ]);
    assert!(good.status.success(), "{good:?}");
    assert_eq!(good.stdout, b"42\n42\n41\n2\n");
    for source in [
        "our p()={my g(x:missing_type)=1;2}\nsay 3",
        "our p()={my g(_:missing_type)=1;2}\nsay 3",
        "our p()={my g():((missing_type))=1;2}\nsay 3",
    ] {
        let result = cli(&["run", "-e", source]);
        assert!(!result.status.success(), "{result:?}");
        assert!(result.stdout.is_empty());
        let start = source.find("missing_type").unwrap();
        let end = start + "missing_type".len();
        assert!(
            String::from_utf8_lossy(&result.stderr).contains(&format!(
                "<eval>.yu:{start}..{end}: Unknown(\"missing_type\")"
            )),
            "{source}: {result:?}"
        );
    }
}

#[test]
fn discarded_and_grouped_annotations_are_checked_before_output() {
    let good = cli(&[
        "run",
        "-e",
        include_str!("fixtures/discarded-local-type-names.yu"),
    ]);
    assert!(good.status.success(), "{good:?}");
    assert_eq!(good.stdout, b"41\n2\n1\n2\n2\n2\n");
    for source in [
        "our p()={my _:missing_type=1;2}\nsay 3",
        "our p()={my (n:missing_type)=1;2}\nsay 3",
        r"our p()={my f=\((_:list ((missing_type))))->1;2}
say 3",
    ] {
        let result = cli(&["run", "-e", source]);
        assert!(!result.status.success(), "{result:?}");
        assert!(result.stdout.is_empty());
        let start = source.find("missing_type").unwrap();
        let end = start + "missing_type".len();
        assert!(
            String::from_utf8_lossy(&result.stderr).contains(&format!(
                "<eval>.yu:{start}..{end}: Unknown(\"missing_type\")"
            )),
            "{source}: {result:?}"
        );
    }
}

#[test]
fn lexical_reference_annotations_are_checked_before_output() {
    let fixture = include_str!("fixtures/lexical-reference-annotation.yu");
    let good = cli(&["run", "-e", fixture]);
    assert!(good.status.success(), "{good:?}");
    assert_eq!(good.stdout, b"local\nstart\n");
    for scope in [
        "struct ref 'e 'a { own: 'a }",
        "mod foreign:\n    pub struct ref 'e 'a { own: 'a }\nuse foreign::ref",
        "mod foreign:\n    pub struct box 'e 'a { own: 'a }\nuse foreign::box as ref",
    ] {
        let bad = format!("{scope}\nmy $s = \"x\"\nmy actual: ref _ str = &s\nsay 3");
        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("shadow-ref.yu");
        std::fs::write(&path, &bad).unwrap();
        let checked = cli(&["check", "--types-full", path.to_str().unwrap()]);
        assert!(!checked.status.success(), "{bad}: {checked:?}");
        assert!(checked.stdout.is_empty(), "{bad}: {checked:?}");
        let run = cli(&["run", "-e", &bad]);
        assert!(!run.status.success(), "{bad}: {run:?}");
        assert!(run.stdout.is_empty(), "{bad}: {run:?}");
    }

    // A separately linked band has its own lexical scope.
    let root = tempfile::tempdir().unwrap();
    let entry = root.path().join("main.yu");
    std::fs::write(
        root.path().join("reader.yu"),
        r#"use std::prelude::ref as rtype
pub read() = {my $s = "x"; my actual: rtype _ str = &s; actual.get()}"#,
    )
    .unwrap();
    std::fs::write(
        &entry,
        "mod reader;\nstruct ref 'e 'a { own: 'a }\nsay: reader::read()",
    )
    .unwrap();
    let checked = cli(&["check", "--types-full", entry.to_str().unwrap()]);
    assert!(checked.status.success(), "{checked:?}");
    let run = cli(&["run", entry.to_str().unwrap()]);
    assert!(run.status.success(), "{run:?}");
    assert_eq!(run.stdout, b"x\n");
    // A child file inherits its parent type name unless it explicitly imports another.
    std::fs::write(
        root.path().join("reader.yu"),
        r#"pub read() = {my $s = "x"; my actual: ref _ str = &s; actual.get()}"#,
    )
    .unwrap();
    let bad = cli(&["check", "--types-full", entry.to_str().unwrap()]);
    assert!(!bad.status.success(), "{bad:?}");
    let run = cli(&["run", entry.to_str().unwrap()]);
    assert!(!run.status.success() && run.stdout.is_empty(), "{run:?}");
}

#[test]
fn unused_inline_ascription_reports_written_name_before_output() {
    for body in [
        "our p()={my unused=(1 as ((missing_type)));2}",
        "our p()=(1 as missing_type int)",
        "our p()=([] as list (missing_type int))",
        "our p()=(1, 2) as (int, missing_type int)",
        "our f(x:missing_type int)=7",
        "our f(x):missing_type int=x",
        "our f(x:list (missing_type int))=7",
        "our p()=(1, 2) as (int, missing_type)",
        "our p()=({x:1,y:2,} as {x:int,y:missing_type})",
        "our p()=((1, 2), 3) as ((int, missing_type), int)",
        "our p()=[] as list (int, missing_type)",
        "our p()=({x:1,y:[2],} as {x:int,y:list missing_type})",
        "our p()=({x:1,} as {x?:int,x:missing_type})",
    ] {
        let source = format!("// 型 🦋\n{body}\nsay 3");
        let start = source.find("missing_type").unwrap();
        let end = start + "missing_type".len();
        for flags in [
            &["run"][..],
            #[cfg(feature = "cps-experiment")]
            &["run", "--experimental-cps"][..],
        ] {
            let out = cli(&[flags, &["-e", &source]].concat());
            assert!(!out.status.success(), "{source}: {out:?}");
            assert!(out.stdout.is_empty());
            assert!(
                String::from_utf8_lossy(&out.stderr).contains(&format!(
                    "<eval>.yu:{start}..{end}: Unknown(\"missing_type\")"
                )),
                "{source}: {out:?}"
            );
        }
        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("inline-product.yu");
        std::fs::write(&path, &source).unwrap();
        let out = cli(&["check", "--types-full", path.to_str().unwrap()]);
        assert!(!out.status.success(), "{source}: {out:?}");
        assert!(out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(&format!(
                "inline-product.yu:{start}..{end}: Unknown(\"missing_type\")"
            )),
            "{source}: {out:?}"
        );
    }
}

#[test]
fn unused_qualified_inline_heads_report_before_output() {
    // The existing outer TypeExpression span includes the leading space
    // after `as`; nested members and path tails start at the written token.
    for (body, name, spelling) in [
        (
            "our p(x)=x as std::text::regex::captures int",
            "captures",
            "::captures",
        ),
        (
            "our p(x)=x as std::text::regex::absent int",
            "absent",
            "::absent",
        ),
        (
            "our p(x:std::text::regex::captures int)=x",
            "captures",
            "::captures",
        ),
        (
            "our p(x)=x as (int,std::text::regex::captures)",
            "captures",
            "::captures",
        ),
        (
            "our p(x)=x as std::text::path::of_bytes int",
            "of_bytes",
            "::of_bytes",
        ),
        (
            "our p(x)=x as std::text::path::absent int",
            "absent",
            "::absent",
        ),
        ("our p(x)=x as (int,absent::item)", "absent", "absent::item"),
        ("our p(x)=x as {a:absent::item}", "absent", "absent::item"),
        (
            "our p(x)=x as {a?:int,a:absent::item}",
            "absent",
            "absent::item",
        ),
        (
            "our p(x)=x as list (int,absent::item)",
            "absent",
            "absent::item",
        ),
        (
            "our p(x)=x as (int,std::control::var::absent)",
            "absent",
            "::absent",
        ),
        (
            "our p(x)=x as (int,std::data::list::absent)",
            "absent",
            "::absent",
        ),
        (
            "our p()=(1 as absent::item int)",
            "absent",
            " absent::item int",
        ),
        (
            "our p(x)=x as absent::ref _ int",
            "absent",
            " absent::ref _ int",
        ),
        (
            "our p()=([] as list (absent::item int))",
            "absent",
            "absent::item int",
        ),
        (
            "our p()=(1,2) as (int,absent::item int)",
            "absent",
            "absent::item int",
        ),
        (
            "our p()=({x:1,} as {x:absent::item int})",
            "absent",
            "absent::item int",
        ),
        (
            "our p()=({x:1,} as {x?:int,x:absent::item int})",
            "absent",
            "absent::item int",
        ),
        (
            "our p(x)=x as std::control::var::absent int",
            "absent",
            "::absent",
        ),
        (
            "our p(x)=x as std::data::list::absent int",
            "absent",
            "::absent",
        ),
    ] {
        let source = format!("// 型 🦋\n{body}\nsay 3");
        let start = source.rfind(spelling).unwrap();
        let end = start + spelling.len();
        for flags in [
            &["run"][..],
            #[cfg(feature = "cps-experiment")]
            &["run", "--experimental-cps"][..],
        ] {
            let out = cli(&[flags, &["-e", &source]].concat());
            assert!(
                !out.status.success() && out.stdout.is_empty(),
                "{source}: {out:?}"
            );
            assert!(
                String::from_utf8_lossy(&out.stderr)
                    .contains(&format!("<eval>.yu:{start}..{end}: Unknown(\"{name}\")")),
                "{source}: {out:?}"
            );
        }
        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("model.yu");
        std::fs::write(&path, &source).unwrap();
        let entry = root.path().join("main.yu");
        std::fs::write(&entry, "mod model;\nsay 3\n").unwrap();
        for args in [&["check", "--types-full"][..], &["run"][..]] {
            let out = cli(&[args, &[entry.to_str().unwrap()]].concat());
            assert!(
                !out.status.success() && out.stdout.is_empty(),
                "{source}: {out:?}"
            );
            assert!(
                String::from_utf8_lossy(&out.stderr)
                    .contains(&format!("model.yu:{start}..{end}: Unknown(\"{name}\")")),
                "{source}: {out:?}"
            );
        }
    }
}

#[test]
fn direct_named_lambda_checks_local_type_before_output() {
    let good = cli(&[
        "run",
        "-e",
        r"our f:()->int=\()->{my x:((int))=41;x+1}
say: f()",
    ]);
    assert!(good.status.success(), "{good:?}");
    assert_eq!(good.stdout, b"42\n");

    for source in [
        r"our f=\()->{my x:missing_type=1;2}
say 3",
        r"our f:()->int=\()->{my x:missing_type=1;2}
say 3",
        r"our f=\(x:((missing_type)))->1
say 3",
    ] {
        let bad = cli(&["run", "-e", source]);
        assert!(!bad.status.success(), "{bad:?}");
        assert!(bad.stdout.is_empty());
        let start = source.find("missing_type").unwrap();
        let end = start + "missing_type".len();
        assert!(
            String::from_utf8_lossy(&bad.stderr).contains(&format!(
                "<eval>.yu:{start}..{end}: Unknown(\"missing_type\")"
            )),
            "{source}: {bad:?}"
        );
    }
}

#[test]
fn unused_local_lambda_annotation_names_are_checked() {
    let good = cli(&[
        "run",
        "-e",
        r"our p()={my f=\(x:((int)))->x+1;f 41}
say: p()",
    ]);
    assert!(good.status.success(), "{good:?}");
    assert_eq!(good.stdout, b"42\n");
    let bad = cli(&[
        "run",
        "-e",
        r"our p()={my f=\(x:list ((missing_type)))->1;2}
say 3",
    ]);
    assert!(!bad.status.success(), "{bad:?}");
    assert!(bad.stdout.is_empty());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("missing_type"));
}

#[test]
fn unused_local_annotation_names_are_checked() {
    let source = include_str!("fixtures/local-value-type-names.yu");
    let good = cli(&["run", "-e", source]);
    assert!(good.status.success(), "{good:?}");
    assert_eq!(good.stdout, b"3\n2\n2\n2\n2\n2\n");
    let bad = cli(&[
        "run",
        "-e",
        "our p()={my x:list ((missing_type))=1;2}\nsay 3",
    ]);
    assert!(!bad.status.success(), "{bad:?}");
    assert!(bad.stdout.is_empty());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("missing_type"));
}

#[test]
fn tagged_record_cases_keep_required_field_views_and_check_dormant_types() {
    let source = include_str!("fixtures/tagged-record-case.yu");
    let valid = cli(&["run", "-e", source]);
    assert!(valid.status.success(), "{valid:?}");
    assert_eq!(valid.stdout, b"41.0\n41\n41.0\n41\n41\n42\n41\n43\n44\n");
    for bad in [
        "our p(n:int)=case (:pt {a:n,b:true}): :pt {a:x,b:y}->x, :pt {a:x,b:y}->{my wrong:int=true;wrong}\nsay 3",
        "our p(n:int)=case (:pt {a:n,b:true}): :pt {a:x,b:y}->x, :pt {a:(z:missing_type),b:w}->0\nsay: p 41",
    ] {
        let rejected = cli(&["run", "-e", bad]);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(rejected.stdout.is_empty());
    }
}

#[test]
fn grouped_nominal_cases_match_and_check_unselected_arms() {
    let good = cli(&[
        "run",
        "-e",
        include_str!("fixtures/grouped-nominal-case.yu"),
    ]);
    assert!(good.status.success(), "{good:?}");
    assert_eq!(good.stdout, b"20.5\n20.5\n20.5\n9\n(0.0, 20.5, 0.0)\n0\n");
    let bad = cli(&[
        "run",
        "-e",
        "pub f()=case opt::just 41: ((opt::just n))->0, ((opt::just (n:bool)))->1, _->2\nsay 3",
    ]);
    assert!(!bad.status.success(), "{bad:?}");
    assert!(bad.stdout.is_empty());
    let stderr = String::from_utf8_lossy(&bad.stderr);
    assert!(
        stderr.contains("type mismatch") || stderr.contains("InconsistentTypes"),
        "{bad:?}"
    );
}

#[test]
fn grouped_scalar_case_annotations_keep_views_and_reject_dormant_mismatches() {
    let good = cli(&[
        "run",
        "-e",
        include_str!("fixtures/grouped-scalar-case-annotation.yu"),
    ]);
    assert!(good.status.success(), "{good:?}");
    assert_eq!(good.stdout, b"41.0\n1\n41.0\n42\n(41.0, (41, true))\n(41.0, 41, true)\n41.0\n(41.0, true, 2)\n(41.0, true)\n");
    let bad = cli(&[
        "run",
        "-e",
        "our f(n:int)=case n: _->1, x:((bool))->0\nsay 3",
    ]);
    assert!(!bad.status.success(), "{bad:?}");
    assert!(bad.stdout.is_empty());
    let stderr = String::from_utf8_lossy(&bad.stderr);
    assert!(
        stderr.contains("type mismatch") || stderr.contains("InconsistentTypes"),
        "{bad:?}"
    );
}

#[test]
fn tagged_scalar_annotations_keep_order_and_check_dormant_types() {
    let source = include_str!("fixtures/tagged-scalar-annotation.yu");
    let valid = cli(&["run", "-e", source]);
    assert!(valid.status.success(), "{valid:?}");
    assert_eq!(valid.stdout, b"41.0\n41\n41.0\n41\n41.0\n8\n42.0\n");
    for bad in [
        "our p(n:int)=case (:pt n): :pt (x:float)->x, :pt y->{my wrong:int=true;y}\nsay 3",
        "our p(n:int)=case (:pt n): :pt x->x, :pt (y:missing_type)->y\nsay: p 41",
    ] {
        let rejected = cli(&["run", "-e", bad]);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(rejected.stdout.is_empty());
    }
}

#[test]
fn grouped_stored_arrows_check_and_run_the_declared_view() {
    let source = include_str!("fixtures/grouped-stored-arrow.yu");
    let valid = cli(&["run", "-e", source]);
    assert!(valid.status.success(), "{valid:?}");
    assert_eq!(
        valid.stdout,
        b"6\n41.0\n3\n42\n7\n8\n18\n9\n19\n11\n42\n9\n"
    );
    for bad in [
        r"our p()={my f:((int)->(int))=\x->true;1}
say 3",
        r"our p()={my f:((int)->[](int))=\x->{say x;x};1}
say 3",
        "our p(n:(missing_type))=1\nsay 3",
    ] {
        let rejected = cli(&["run", "-e", bad]);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(rejected.stdout.is_empty());
    }
}

#[test]
fn stored_arrows_check_and_run_the_declared_view() {
    let source = include_str!("fixtures/stored-arrow.yu");
    let valid = cli(&["run", "-e", source]);
    assert!(valid.status.success(), "{valid:?}");
    assert_eq!(
        valid.stdout,
        b"6\n41.0\n3\n42\n7\n8\n18\n9\n19\n11\n42\n9\n"
    );
    for bad in [
        r"our p()={my f:int->int=\x->true;1}
say 3",
        r"our p()={my f:int->[]int=\x->{say x;x};1}
say 3",
    ] {
        let rejected = cli(&["run", "-e", bad]);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(rejected.stdout.is_empty());
    }
}

#[test]
fn annotated_tuple_paths_keep_the_typed_view_and_check_all_arms() {
    let source = include_str!("fixtures/annotated-tuple-paths.yu");
    let valid = cli(&["run", "-e", source]);
    assert!(valid.status.success(), "{valid:?}");
    assert_eq!(
        valid.stdout,
        b"(41.0, true, 2, ((41, true), 2))\n41\n41.0\n(41, true)\n41\n(41.0, true)\n"
    );
    let bad = cli(&[
        "run",
        "-e",
        "say: case (:pt (1,true)): :pt ((n:float),b) -> n, :pt (a,b) -> {my wrong:int=true;wrong}",
    ]);
    assert!(!bad.status.success(), "{bad:?}");
    assert!(bad.stdout.is_empty());
}

#[test]
fn directly_nested_tag_cases_use_the_same_leaf_domain() {
    let source = include_str!("fixtures/nested-tag-case.yu");
    let valid = cli(&["run", "-e", source]);
    assert!(valid.status.success(), "{valid:?}");
    assert_eq!(
        valid.stdout,
        b"31\n11\n31\n(1, 2)\n7\n()\n8\n41\n42\n7\n7\n[3, 4]\n5\n()\n9\n"
    );
    let invalid = source.replace(
        ":outer (:inner false) -> 2\n    _ -> {say 99; 3}",
        ":outer (:inner false) if true -> 2",
    );
    assert_ne!(source, invalid);
    let bad = cli(&["run", "-e", &invalid]);
    assert!(!bad.status.success() && bad.stdout.is_empty(), "{bad:?}");
}

#[test]
fn tagged_scalar_cases_check_all_arms_and_use_ordered_coverage() {
    let source = include_str!("fixtures/tagged-scalar-case.yu");
    let valid = cli(&["run", "-e", source]);
    assert!(valid.status.success(), "{valid:?}");
    assert_eq!(
        valid.stdout,
        b"31\n11\n31\nfalse\n(1, 2)\n0\n8\n(42, 8)\n(7, 8)\n8\n"
    );
    for arm in [
        ":entry b -> {my wrong:int=true;b}",
        "_ -> {my wrong:int=true;wrong}",
        ":entry b if 3 -> b",
    ] {
        let source = format!("our p()=case (:entry 1): :entry a->a, {arm}\nsay p()");
        let bad = cli(&["run", "-e", &source]);
        assert!(!bad.status.success(), "{source}: {bad:?}");
        assert!(bad.stdout.is_empty());
    }
    let fallback = "our p()=case (:entry 1):\n    :entry a -> a\n    :entry b ->\n        my ignored = (case 'go 0: _ -> 0)\n        say 99\n        b\nsay p()";
    let valid = cli(&["run", "-e", fallback]);
    assert!(valid.status.success(), "{valid:?}");
    assert_eq!(valid.stdout, b"1\n");
    let bad = cli(&[
        "run",
        "-e",
        &fallback.replace("say 99", "my wrong:int=true"),
    ]);
    assert!(!bad.status.success(), "{bad:?}");
    assert!(bad.stdout.is_empty());
}

#[test]
fn tagged_tuple_cases_check_all_arms_and_run_only_the_selected_arm() {
    let source = include_str!("fixtures/tagged-tuple-case.yu");
    let valid = cli(&["run", "-e", source]);
    assert!(valid.status.success(), "{valid:?}");
    assert_eq!(
        valid.stdout,
        b"true\n0\ntrue\n0\nfalse\n1\n((42, true), (0, false), (1, true))\n"
    );

    let invalid =
        "our p()=case (:pt (1,true)): :pt (a,b) -> b, :pt (x,y) -> {my wrong:int=true;y}\nsay p()";
    let bad = cli(&["run", "-e", invalid]);
    assert!(!bad.status.success(), "{bad:?}");
    assert!(bad.stdout.is_empty());
    let diagnostic = String::from_utf8(bad.stderr).unwrap();
    assert!(
        diagnostic.contains("bool is not int") || diagnostic.contains("InconsistentTypes"),
        "{diagnostic}"
    );
}

#[test]
fn syntax_hints_name_the_innermost_missing_token_at_the_original_site() {
    let mut source = "// 和文 🦋\r\nsay [(1 + 2".to_owned();
    for close in [')', ']'] {
        let out = cli(&["run", "-e", &source]);
        assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
        let err = String::from_utf8(out.stderr).unwrap();
        let end = source.len();
        assert!(err.contains(&format!("{end}..{end}: Syntax")), "{err}");
        assert!(err.contains("2 | say [(1 + 2"), "{err}");
        assert!(err.contains(&format!("hint: expected `{close}`")), "{err}");
        source.push(close);
    }
    let out = cli(&["run", "-e", &source]);
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    assert_eq!(out.stdout, b"[3]\n");

    let out = cli(&["run", "-e", "say 1; ]"]);
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(err.contains("7..8: Syntax"), "{err}");
    assert!(err.contains("hint: unexpected syntax"), "{err}");
}

#[test]
fn syntax_insertion_keeps_character_columns_and_shows_the_edit_in_context() {
    let line = "say (\"和🦋\"";
    let out = cli(&["run", "-e", line]);
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(err.contains("line 1, column 10"), "{err}");
    assert!(err.contains(&format!("| {}^", " ".repeat(11))), "{err}");

    let out = cli(&["run", "-e", &format!("{line}\r\n")]);
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(err.contains("line 2, column 1"), "{err}");
    assert!(err.contains(&format!("1 | {line}\n    2 | ")), "{err}");
    assert!(err.contains("hint: expected `)`"), "{err}");
}

#[test]
fn syntax_hint_uses_the_child_module_source() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.yu");
    std::fs::write(&entry, "mod child;\nsay 1\n").unwrap();
    let child = "// 和文 🦋\r\nour xs = [1, 2";
    std::fs::write(dir.path().join("child.yu"), child).unwrap();
    let out = cli(&["check", entry.to_str().unwrap()]);
    assert!(!out.status.success(), "{out:?}");
    let err = String::from_utf8(out.stderr).unwrap();
    let end = child.len();
    assert!(
        err.contains(&format!("child.yu:{end}..{end}: Syntax")),
        "{err}"
    );
    assert!(err.contains("2 | our xs = [1, 2"), "{err}");
    assert!(err.contains("hint: expected `]`"), "{err}");
}

#[test]
fn unsupported_calls_keep_the_source_range_and_offer_a_verified_repair() {
    let declaration = "struct point {x:int,y:int}\n";
    let use_site = "my p = point {x:1,y:2}\nsay p";
    let out = cli(&["run", "-e", &format!("{declaration}{use_site}")]);
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(err.contains("54..55: Unsupported(FieldTail)"), "{err}");
    assert!(err.contains("3 | say p"), "{err}");
    assert!(err.contains("impl Display point"), "{err}");
    let fix = "impl Display point:\n    pub p.show = \"%{p.x}\"\n";
    let out = cli(&["run", "-e", &format!("{declaration}{fix}{use_site}")]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"1\n");

    let out = cli(&["run", "-e", r#"say """\u{D800}""""#]);
    assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(err.contains("Unsupported(StringLiteral)"), "{err}");
    assert!(err.contains("hint: ") && err.contains("escapes"), "{err}");
    assert!(!err.contains("Display"));
}

#[test]
fn a_leftover_effect_is_named_and_the_offered_repairs_compile() {
    let ask = "act ask:\n    our get: () -> int\nstruct p {x:int}\n";
    let twice = "my twice() =\n    my a = ask::get()\n    my b = ask::get()\n    a + b\n";
    let once = "my run() = catch twice():\n    ask::get(), k -> k 5\n";
    let again = "my run(f: [_] int) = catch f:\n    ask::get(), k -> run (k 5)\n    v -> v\n";
    let role = |row: &str| format!("role R 'a:\n    our a.go: {row}int\n");
    let bare = "impl R p:\n    our a.go = ask::get()\n";
    let used = "say (p {x:1}).go";
    let check = |program: &str| cli(&["run", "-e", program]);
    let rejected = |program: String, parts: &[&str]| {
        let out = check(&program);
        assert!(!out.status.success() && out.stdout.is_empty(), "{program}");
        let err = String::from_utf8(out.stderr).unwrap();
        assert!(err.contains("hint: ") && !err.contains("Mark"), "{err}");
        for part in parts {
            assert!(err.contains(part), "{part}: {err}");
        }
    };
    let accepted = |program: String, expected: &str| {
        let out = check(&program);
        assert!(out.status.success(), "{program}: {out:?}");
        assert_eq!(String::from_utf8(out.stdout).unwrap(), expected);
    };
    // §5.3. The second request passes the handler of the first one.
    rejected(
        format!("{ask}{twice}{once}say (run())"),
        &[
            "Unhandled(\"ask::get\")",
            "    my b = ask::get()",
            "after `k`",
        ],
    );
    accepted(format!("{ask}{twice}{again}say (run (twice()))"), "10\n");
    // §6.1. A role signature without a row declares a pure result.
    let implementation = "    our a.go = ask::get()";
    rejected(
        format!("{}{ask}{bare}{used}", role("")),
        &["UndeclaredEffect(\"ask\")", implementation, "`[ask]`"],
    );
    let handled = "say (catch (p {x:1}).go:\n    ask::get(), k -> k 5)";
    accepted(format!("{}{ask}{bare}{handled}", role("[ask] ")), "5\n");
    let wrapped = "impl R p:\n    our a.go = run (ask::get())\n";
    accepted(format!("{}{ask}{again}{wrapped}{used}", role("")), "5\n");
    // The implementation itself fixes the row of an associated type.
    let own = |row: &str| {
        format!(
            "role R 'a:\n    type eff\n    our a.go: [eff] int\n{ask}\
             impl R p:\n    type eff = [{row}]\n    our a.go = ask::get()\n"
        )
    };
    rejected(
        format!("{}{used}", own("")),
        &[
            "UndeclaredEffect(\"ask\")",
            "from a `type` of the implementation",
        ],
    );
    accepted(format!("{}{handled}", own("ask")), "5\n");
    // An error is an effect too, and a value of a wrong type is not.
    let bad = "struct p {x:int}\nerror bad:\n    big int\n";
    rejected(
        format!(
            "{}{bad}impl R p:\n    our a.go = fail bad::big 1\n{used}",
            role("")
        ),
        &["UndeclaredEffect(\"bad\")", "`[bad]`"],
    );
    let out = check(&format!(
        "{}{ask}impl R p:\n    our a.go = \"x\"\n{used}",
        role("")
    ));
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(err.contains("InconsistentTypes"), "{err}");
    // The library calls this body, which still belongs to the program.
    rejected(
        format!("{ask}impl Display p:\n    our a.show = \"%{{ask::get()}}\"\nsay (p {{x:1}})"),
        &["UndeclaredEffect(\"ask\")", "    our a.show ="],
    );
}

#[test]
fn a_function_field_names_the_effect_outside_its_type() {
    let ask = "act ask:\n    our get: () -> int\nmy both() = ask::get()\n";
    let field = |row: &str| format!("{ask}struct s {{f: () -> {row}int}}\n");
    let check = |program: &str| {
        let out = cli(&["run", "-e", program]);
        let text = |bytes| String::from_utf8(bytes).unwrap();
        (out.status.success(), text(out.stdout), text(out.stderr))
    };
    // §4.6. A field without a row accepts only a pure function.
    for (body, line) in [
        ("my v = s {f: both}", "my v = s {f: both}"),
        ("my v = s {f: \\() -> ask::get()}", "ask::get()}"),
        ("my v = s {f: ask::get}", "s {f: ask::get}"),
        ("my make() = s {f: both}", "my make() ="),
        ("my v = [s {f: both}]", "my v = ["),
        (
            "role R 'a:\n    our a.go: int\nimpl R int:\n    our a.go = (s {f: both}).f()\nsay (1).go",
            "    our a.go = (s",
        ),
    ] {
        let (ok, _, err) = check(&format!("{}{body}", field("")));
        assert!(!ok, "{body}");
        for part in ["UndeclaredEffect(\"ask\")", line, "declare `[ask]`"] {
            assert!(err.contains(part), "{body}: {part}: {err}");
        }
    }
    let run = "my run(f: [_] int) = catch f:\n    ask::get(), k -> run (k 5)\n    v -> v\n";
    let inside = format!("{}{run}my v = s {{f: \\() -> run (both())}}\n", field(""));
    let (ok, out, err) = check(&format!("{inside}say (v.f())"));
    assert!(ok && out == "5\n", "{err}");
    let declared = format!("{}{run}my v = s {{f: both}}\n", field("[ask] "));
    let (ok, out, err) = check(&format!("{declared}say (run (v.f()))"));
    assert!(ok && out == "5\n", "{err}");
    // A value of a wrong type is still the reason when both are present.
    let wide = format!("{ask}struct s {{f: () -> int, g: int}}\n");
    for body in [
        "my v = s {f: both, g: \"x\"}",
        "my v = s {f: \\() -> \"x\", g: 1}",
    ] {
        let (ok, _, err) = check(&format!("{wide}{body}"));
        assert!(!ok && err.contains("InconsistentTypes"), "{body}: {err}");
    }
}

#[test]
fn an_exit_outside_its_scope_is_named_with_its_own_repair() {
    let check = |program: &str| {
        let out = cli(&["run", "-e", program]);
        let err = String::from_utf8(out.stderr).unwrap();
        assert!(!err.contains("Mark") && !err.contains("`catch`"), "{err}");
        (out.status.success(), out.stdout, err)
    };
    // §3c.4.
    let pure = "struct s {f: () -> int}\n";
    for (program, cause) in [
        ("return 1".into(), "Unhandled(\"return\")"),
        ("return".into(), "Unhandled(\"return\")"),
        (
            "my f x = return x\nsay (f 1)".into(),
            "Unhandled(\"return\")",
        ),
        (
            "my f = sub 'a: \\x -> 'a.return x\nsay (f 1)".into(),
            "Unhandled(\"return\")",
        ),
        (
            format!("{pure}my v = s {{f: \\() -> return 1}}"),
            "UndeclaredEffect(\"return\")",
        ),
    ] {
        let (ok, _, err) = check(&program);
        assert!(!ok && err.contains(cause), "{program}: {err}");
        assert!(err.contains("a `sub:` body"), "{program}: {err}");
    }
    for program in [
        "my f x = sub: return x\nsay (f 1)".into(),
        "my f x = return x\nsay (sub: f 1)".into(),
        format!("{pure}my v = s {{f: \\() -> sub: return 1}}\nsay (v.f())"),
    ] {
        let (ok, out, err) = check(&program);
        assert!(ok && out == b"1\n", "{program}: {err}");
    }
    // §3c.2.
    for name in ["last", "next", "redo"] {
        let (ok, _, err) = check(name);
        assert!(
            !ok && err.contains(&format!("Unhandled({name:?})")),
            "{err}"
        );
        assert!(err.contains("the body of a `for`"), "{err}");
    }
    let (ok, out, err) = check("my stop() = last\nfor x in [1, 2]:\n    say x\n    stop()");
    assert!(ok && out == b"1\n", "{err}");
    let stored = "struct s {f: () -> [loop] ()}\nmy v = s {f: \\() -> last}\n";
    let (ok, out, err) = check(&format!("{stored}for x in [1, 2]:\n    say x\n    v.f()"));
    assert!(ok && out == b"1\n", "{err}");
    // An act of the program can use the same words.
    let own = "act loop:\n    our last: () -> int\nsay (loop::last())";
    let out = cli(&["run", "-e", own]);
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(err.contains("an arm for `loop::last`"), "{err}");
}

#[test]
fn inline_accepts_all_spellings_and_preserves_the_source() {
    for args in [
        &["run", "-e", "my x = 40\nsay: x + 2"][..],
        &["run", "--eval", "say 42", "--depth", "1024"],
        &["run", "--eval=say 42"],
    ] {
        let out = cli(args);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"42\n");
    }
    let out = cli(&["run", "--print-roots", "-e", "-42"]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"run roots [-42]\n");
}

#[test]
fn piped_stdin_is_selected_only_if_no_source_is_given() {
    for args in [&["run"][..], &["run", "-"]] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_yulang"))
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(b"say 42\n").unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout, b"42\n");
    }
}

#[test]
fn conflicting_inputs_and_failed_checks_cannot_emit_output() {
    for args in [
        &["run", "-e"][..],
        &["run", "--eval="],
        &["run", "-e", "say 1", "-"],
        &["run", "missing.yu", "--eval=say 2"],
        &["run", "-e", "say 3", "--eval", "say 4"],
        &["run", "file.yu", "second.yu"],
    ] {
        let out = cli(args);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("usage:"),
            "{out:?}"
        );
    }
    let out = cli(&["run", "-e", "say 1\nmy f x = missing"]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("<eval>.yu"));
}

#[test]
fn unsupported_hosts_reject_only_requests_that_reach_them() {
    let out = cli(&[
        "run",
        "--host",
        "unsupported",
        "-e",
        "std::time::clock::now()",
    ]);
    assert!(!out.status.success());
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(err.contains("runtime error [yulang.unsupported-host-capability]: host capability std::time::clock is not available in this runtime"));
    assert!(err.contains(
        "    --> line 1, column 1\n    1 | std::time::clock::now()\n      | ^^^^^^^^^^^^^^^^^^^^^\n"
    ));
    assert!(err.contains("note: application occurs here\n    --> line 1, column 1\n    1 | std::time::clock::now()\n      | ^^^^^^^^^^^^^^^^^^^^^^^"));
    for src in ["std::io::console::out::write \"hi\"", "say 42"] {
        let out = cli(&["run", "--host=unsupported", "-e", src]);
        assert!(!out.status.success());
        assert!(out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("host capability std::io::console::out")
        );
    }
    let out = cli(&[
        "run",
        "--host",
        "native",
        "--print-roots",
        "-e",
        "(std::time::clock::now()).epoch_nanos > 0",
    ]);
    assert!(out.status.success());
    assert_eq!(out.stdout, b"run roots [true]\n");
}

fn inspect(flag: &str, source: &str) -> Output {
    let result = check_stdin(flag, source);
    assert!(result.status.success(), "{result:?}");
    result
}

fn check_stdin(flag: &str, source: &str) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(["check", flag, "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    cmd.stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
        .unwrap();
    cmd.wait_with_output().unwrap()
}

#[test]
fn heredoc_delimiters_and_indent_are_checked_before_evaluation() {
    let valid = cli(&[
        "run",
        "-e",
        r#"say """unquoted"""
say """"a """ b""""
say """
    上

    下
    """"#,
    ]);
    assert!(valid.status.success(), "{valid:?}");
    assert_eq!(
        String::from_utf8(valid.stdout).unwrap(),
        "unquoted\na \"\"\" b\n上\n\n下\n"
    );

    let source = "say \"before\"\nmy unused() = \"\"\"\n    first\n  足りない\n    \"\"\"";
    let at = source.find('足').unwrap();
    for out in [
        cli(&["run", "-e", source]),
        check_stdin("--types-full", source),
    ] {
        assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
        let err = String::from_utf8(out.stderr).unwrap();
        assert!(
            err.contains(&format!(
                ":{at}..{}: string line indented by 2, expected at least 4",
                at + '足'.len_utf8()
            )),
            "{err}"
        );
        assert!(err.contains("closing quotes"), "{err}");
    }
}

#[test]
fn invalid_unicode_scalars_fail_even_in_unused_strings() {
    for (source, literal) in [
        (
            r#"our latent() = """
    \u{D800}
    """
7"#,
            r#""""
    \u{D800}
    """"#,
        ),
        (
            r#"our latent() = "\u{D800}"
7"#,
            r#""\u{D800}""#,
        ),
        (
            r#"our outer() = {my latent() = "\u{110000}"; 7}
outer()"#,
            r#""\u{110000}""#,
        ),
        (
            r#"our ignore f = 7
ignore (\() -> "\u{FFFFFFFFF}")"#,
            // The ordinary lambda literal node owns its leading space.
            r#" "\u{FFFFFFFFF}""#,
        ),
    ] {
        let start = source.find(literal).unwrap();
        for out in [
            cli(&["run", "-e", source]),
            check_stdin("--types-full", source),
        ] {
            assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                stderr.contains(&format!(
                    ":{start}..{}: Unsupported(StringLiteral)",
                    start + literal.len()
                )),
                "{stderr}"
            );
        }
    }
    let valid = cli(&[
        "run",
        "-e",
        r#"say "\u{D7FF}\u{E000}\u{10FFFF}"
say "\\u{D800}""#,
    ]);
    assert!(valid.status.success(), "{valid:?}");
    assert_eq!(
        String::from_utf8(valid.stdout).unwrap(),
        "\u{D7FF}\u{E000}\u{10FFFF}\n\\u{D800}\n"
    );
}

#[test]
fn overflow_in_an_unused_float_literal_is_a_source_error() {
    for source in [
        "our dormant() = 1e309\n7",
        "our called() = {my dormant() = 1e309; 7}\ncalled()",
        "our ignore f = 7\nignore (\\() -> 1e309)",
    ] {
        let start = source.find("1e309").unwrap();
        for out in [
            cli(&["run", "-e", source]),
            check_stdin("--types-full", source),
        ] {
            assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                stderr.contains(&format!(":{start}..{}: FloatRange", start + 5)),
                "{stderr}"
            );
        }
    }
    let controls =
        "(1.7976931348623158e308 == 1.7976931348623157e308, (1.0 / 0.0) > 1.7976931348623157e308)";
    let out = cli(&["run", "--print-roots", "-e", controls]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"run roots [(true, true)]\n");
    let text = cli(&["run", "-e", r#"say "1.0e309""#]);
    assert!(text.status.success(), "{text:?}");
    assert_eq!(text.stdout, b"1.0e309\n");
}

#[test]
fn abbreviating_a_closed_type_preserves_the_reopened_scheme_and_argument_order() {
    let mut source = String::from(
        "struct start {v:int}\nstruct leaf {v:int}\nstruct group 'a 'b {left:'a,right:'b}\n\
         our doc () =\n    my s0 = start {v:42}\n",
    );
    for i in 0..130 {
        source.push_str(&format!(
            "    my s{} = group {{left:s{i},right:leaf {{v:1}}}}\n",
            i + 1
        ));
    }
    source.push_str(
        "    s130\nour relay () = doc()\nour right () = (relay()).right\nour small x = x\n",
    );
    let end = "right: () -> leaf\nsmall: 'a -> 'a\n";
    let short = inspect("--types", &source);
    let abbreviated = "() -> group(group(group(group(...), leaf), leaf), leaf)";
    assert_eq!(
        String::from_utf8(short.stdout).unwrap(),
        format!("doc: {abbreviated}\nrelay: {abbreviated}\n{end}")
    );
    assert!(
        String::from_utf8(short.stderr)
            .unwrap()
            .contains("check --types-full")
    );
    let full = inspect("--types-full", &source);
    let result = format!(
        "() -> {}start{}",
        "group(".repeat(130),
        ", leaf)".repeat(130)
    );
    assert_eq!(
        String::from_utf8(full.stdout).unwrap(),
        format!("doc: {result}\nrelay: {result}\n{end}")
    );
    assert!(full.stderr.is_empty());
}

#[test]
fn explicit_unit_reopens_the_same_deep_type_as_an_empty_call() {
    let mut source = String::from(
        "struct leaf {v:int}\nstruct group 'a 'b {left:'a,right:'b}\n\
         our doc () =\n    my s0 = leaf {v:0}\n",
    );
    for i in 0..130 {
        source.push_str(&format!(
            "    my s{} = group {{left:s{i},right:leaf {{v:1}}}}\n",
            i + 1
        ));
    }
    source.push_str("    s130\nour empty () = doc()\nour unit () = doc(())\n");
    source.push_str("our right () = (unit(())).right\n");
    let checked = check_stdin("--types-full", &source);
    assert!(checked.status.success(), "{checked:?}");
    let ty = format!(
        "() -> {}leaf{}",
        "group(".repeat(130),
        ", leaf)".repeat(130)
    );
    assert_eq!(
        String::from_utf8(checked.stdout).unwrap(),
        format!("doc: {ty}\nempty: {ty}\nunit: {ty}\nright: () -> leaf\n")
    );
    assert!(checked.stderr.is_empty());
}

#[test]
fn script_arguments_preserve_boundaries_and_stop_option_parsing() {
    let source = "args::get()";
    for args in [
        &["run", "--print-roots", "-e", source][..],
        &["run", "--print-roots", "-e", source, "--"],
    ] {
        let out = cli(args);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"run roots [[]]\n");
    }
    let out = cli(&[
        "run",
        "--print-roots",
        "-e",
        source,
        "--",
        "",
        "a b",
        "猫",
        "--",
        "--depth",
        "-e",
        "--print-roots",
    ]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        "run roots [[\"\", \"a b\", \"猫\", \"--\", \"--depth\", \"-e\", \"--print-roots\"]]\n"
    );
    let mut child = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(["run", "-", "--", "--print-roots"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"say (args::get())")
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"[--print-roots]\n");
}

#[test]
fn script_arguments_can_be_handled_without_a_host() {
    let out = cli(&["run", "--host=unsupported", "-e", "args::get()"]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("host capability std::io::args"));
    let out = cli(&[
        "run",
        "--host=unsupported",
        "--print-roots",
        "-e",
        "my run (x: [args] _) = catch x: args::get(), k -> k [\"mock\"]\nrun (args::get())",
        "--",
        "real",
    ]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"run roots [[\"mock\"]]\n");
    let out = cli(&[
        "run",
        "-e",
        "act args:\n    our get: () -> list str\nargs::get()",
        "--",
        "real",
    ]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("Unhandled"));
}

#[test]
fn script_arguments_reach_a_library_without_an_entry_reference() {
    let dir = std::env::temp_dir().join(format!("yu-cli-args-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.yu");
    std::fs::write(&entry, "mod reader;\nsay (reader::read())").unwrap();
    std::fs::write(dir.join("reader.yu"), "pub read () = std::io::args::get()").unwrap();
    let out = cli(&["run", entry.to_str().unwrap(), "--", "one", "two"]);
    std::fs::remove_dir_all(dir).unwrap();
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"[one, two]\n");
}

#[test]
fn script_arguments_do_not_hide_a_missing_renderer_in_the_other_arm() {
    let src = include_str!("../../../examples/yumark_cli.yu")
        .replace("use std::mark::paper::*", include_str!("../../../lib/std/yumark/paper.yu"))
        .replace("impl RenderBlock paper str:\n    type effects = []\n    our f.render_block s = flow_box {paragraphs:[s],}\n", "");
    let out = cli(&["run", "-e", &src, "--", "--format", "html"]);
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("Unknown(\"RenderBlock\")"),
        "{out:?}"
    );
    let checked = check_stdin("--types-full", &src);
    assert!(!checked.status.success());
    assert!(
        String::from_utf8_lossy(&checked.stderr).contains("Unknown(\"RenderBlock\")"),
        "{checked:?}"
    );
}

#[test]
fn receiver_free_members_explain_which_annotation_is_missing() {
    let source = "role Zero 'a:\n    our zero: () -> 'a\nimpl Zero int:\n    our zero () = 0\nsay: Zero::zero ()";
    for (text, part) in [
        (source.to_owned(), "concrete result type"),
        (source.replace("() -> ", ""), "our zero: () -> 'a"),
        (
            source.replace("say: Zero::zero ()", "my n:str = Zero::zero ()"),
            "result parameter `str`",
        ),
        (
            "my bad (x:'f 'f) = x\nsay 7".to_owned(),
            "number of type arguments",
        ),
    ] {
        let out = cli(&["run", "-e", &text]);
        assert!(!out.status.success() && out.stdout.is_empty());
        let error = String::from_utf8(out.stderr).unwrap();
        assert!(error.contains(part), "{error}");
    }
}

#[test]
fn dormant_written_scalar_formals_reject_in_both_entryways() {
    for source in ["our f(0:int) = 7\n3", "our f = \\(0:int) -> 7\n3"] {
        let start = source.find("0:int").unwrap();
        for out in [
            cli(&["run", "-e", source]),
            check_stdin("--types-full", source),
        ] {
            assert!(!out.status.success(), "{out:?}");
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                stderr.contains(&format!(":{start}..{}: RefutableParameter", start + 1)),
                "{stderr}"
            );
        }
    }
    let source = "our f(0:never) = 7\nsay 3";
    let out = cli(&["run", "-e", source]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"3\n");
}

#[test]
fn scalar_alias_and_finite_literal_formals_reject_in_both_entryways() {
    let cases: Vec<(String, String)> =
        serde_json::from_str(include_str!("fixtures/written-scalar-formals.json")).unwrap();
    for (source, leaf) in cases {
        for out in [
            cli(&["run", "-e", &source]),
            check_stdin("--types-full", &source),
        ] {
            assert!(
                !out.status.success() && out.stdout.is_empty(),
                "{source}: {out:?}"
            );
            let stderr = String::from_utf8_lossy(&out.stderr);
            let leaf_start = source.find(&leaf).expect(&source);
            assert!(
                stderr.contains(&format!(
                    ":{leaf_start}..{}: RefutableParameter",
                    leaf_start + leaf.len()
                )),
                "{source}: {stderr}"
            );
        }
    }
}

#[test]
fn whole_written_scalar_domains_reject_tests_before_execution() {
    let cases: Vec<(String, String)> = serde_json::from_str(include_str!(
        "fixtures/scalar-formal-domain-mismatches.json"
    ))
    .unwrap();
    for (source, leaf) in cases {
        let results = [
            cli(&["run", "-e", &source]),
            check_stdin("--types-full", &source),
            #[cfg(feature = "cps-experiment")]
            cli(&["run", "--experimental-cps", "-e", &source]),
        ];
        // An opened enum name appears first in its declaration. The
        // formal's own occurrence must be the reported pattern leaf.
        let start = source.rfind(&leaf).unwrap();
        for out in results {
            assert!(
                !out.status.success() && out.stdout.is_empty(),
                "{source}: {out:?}"
            );
            assert!(
                String::from_utf8_lossy(&out.stderr).contains(&format!(
                    ":{start}..{}: RefutableParameter",
                    start + leaf.len()
                )),
                "{source}: {out:?}"
            );
        }
    }
    let controls: Vec<(String, String, bool)> =
        serde_json::from_str(include_str!("fixtures/scalar-formal-domain-controls.json")).unwrap();
    for (source, stdout, cps) in controls {
        let out = cli(&["run", "-e", &source]);
        assert!(out.status.success(), "{source}: {out:?}");
        assert_eq!(out.stdout, stdout.as_bytes());
        // The experimental CPS subset has no standalone integer formal
        // pattern at never or exhaustive or-formal lowering yet. Keep those
        // controls on the ordinary surface, rather than pretending CPS runs.
        if cfg!(feature = "cps-experiment") && cps {
            let out = cli(&["run", "--experimental-cps", "-e", &source]);
            assert!(out.status.success(), "{source}: {out:?}");
            assert_eq!(out.stdout, stdout.as_bytes());
        }
    }
}

#[test]
fn aliases_of_total_scalar_formals_run_and_check() {
    let source = include_str!("fixtures/total-scalar-as-formals.yu");
    let out = cli(&["run", "-e", source]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"42\nfalse\n");
    let out = check_stdin("--types-full", source);
    assert!(out.status.success(), "{out:?}");
}

#[test]
fn an_ambiguous_join_is_a_warning_and_not_a_failure() {
    let source = "struct user_id {raw:int}
cast(x:user_id): int = x.raw
my c = false
my x = if c: 1 else: user_id {raw:7}
my n:int = x
my y = x
n.say
";
    let file = tempfile::Builder::new().suffix(".yu").tempfile().unwrap();
    std::fs::write(file.path(), source).unwrap();
    let path = file.path().to_str().unwrap();
    let start = source.find("y = x").unwrap();
    let message = format!(
        "warning: {path}:{start}..{}: `y` can be int or user_id, and no use expects one of them\n",
        start + 1
    );
    for (args, out) in [
        (vec!["check", path], ""),
        (vec!["run", path], "7\n"),
        (vec!["test", path], "test result: 0 passed; 0 failed\n"),
    ] {
        let result = cli(&args);
        assert!(result.status.success(), "{result:?}");
        assert_eq!(String::from_utf8_lossy(&result.stdout), out, "{args:?}");
        assert_eq!(String::from_utf8_lossy(&result.stderr), message, "{args:?}");
    }
    let types = cli(&["check", "--types", path]);
    assert!(types.status.success(), "{types:?}");
    assert_eq!(String::from_utf8_lossy(&types.stderr), message);
}

#[test]
fn closed_reference_arithmetic_reports_the_original_single_argument_tail() {
    let root = tempfile::tempdir().unwrap();
    let direct = root.path().join("direct.yu");
    for (source, argument) in [
        ("my $n=0\n&n.add 1", "1"),
        ("my $n=0\n1.add &n", "&n"),
        ("my $n=0\n&n.add(1)", "(1)"),
        ("my $n=0\n&n.add()", "()"),
        ("my $n=0\n&n.add: 1", ": 1"),
        ("my $n=0\n&n.add (1+2)", "(1+2)"),
        ("my $n=0\n&n.add /*foo*/ 1", "1"),
        ("my $n=0\n(&n).add 1", "1"),
        ("my $n=0\n{&n.add 1}", "1"),
        ("my $n=0\nmy r = &n\nr.add 1", "1"),
    ] {
        let start = source.rfind(argument).unwrap();
        let diagnostic = format!("{start}..{}: InconsistentTypes", start + argument.len());
        let out = cli(&["run", "-e", source]);
        assert!(!out.status.success(), "{source}: {out:?}");
        assert!(out.stdout.is_empty(), "{source}: {out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(&format!("<eval>.yu:{diagnostic}")),
            "{source}: {out:?}"
        );
        std::fs::write(&direct, source).unwrap();
        let out = cli(&["check", "--types-full", direct.to_str().unwrap()]);
        assert!(!out.status.success(), "{source}: {out:?}");
        assert!(out.stdout.is_empty(), "{source}: {out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(&format!("direct.yu:{diagnostic}")),
            "{source}: {out:?}"
        );
    }

    let linked = "my $n=0\nour bad = &n.add 1\n";
    let child = root.path().join("child.yu");
    let entry = root.path().join("main.yu");
    std::fs::write(child, linked).unwrap();
    std::fs::write(&entry, "mod child;\nsay 3\n").unwrap();
    let start = linked.rfind('1').unwrap();
    let diagnostic = format!("child.yu:{start}..{}: InconsistentTypes", start + 1);
    for flags in ["check", "run"] {
        let out = cli(&[flags, entry.to_str().unwrap()]);
        assert!(!out.status.success(), "{out:?}");
        assert!(out.stdout.is_empty(), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(&diagnostic),
            "{out:?}"
        );
    }
}

#[test]
fn reference_arithmetic_diagnostic_preserves_other_selection_and_shape_checks() {
    for (source, expected) in [
        ("my $n=0\nmy read = &n.get\n&n = 2\nsay: read()", "2\n"),
        ("my $n=0\nsay: $n.add 1", "1\n"),
        (
            "struct point {x:int} with:\n    pub p.add b = p.x + b\nmy x=point {x:2}\nsay: x.add 3",
            "5\n",
        ),
        ("cast(x:str): int=4\nsay: (3).add \"x\"", "7\n"),
    ] {
        let out = cli(&["run", "-e", source]);
        assert!(out.status.success(), "{source}: {out:?}");
        assert_eq!(out.stdout, expected.as_bytes(), "{source}");
    }
    for (source, issue) in [
        ("true.add 1", "0..10"),
        ("my $n=0\n&n.get 1", "8..16"),
        ("my $n=0\n(&n) + 1", "8..16"),
    ] {
        let out = cli(&["run", "-e", source]);
        assert!(
            !out.status.success() && out.stdout.is_empty(),
            "{source}: {out:?}"
        );
        assert!(
            String::from_utf8_lossy(&out.stderr)
                .contains(&format!("<eval>.yu:{issue}: InconsistentTypes")),
            "{source}: {out:?}"
        );
    }
    let out = cli(&["run", "-e", "my $n=0\n&n.add(1,2)"]);
    assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr)
            .contains("type shape `int` is not compatible with required shape `function`"),
        "{out:?}"
    );
}

#[test]
fn ordinary_unit_role_formals_preserve_the_call_and_effect_order() {
    let src = include_str!("fixtures/ordinary-unit-role-argument.yu");
    let out = cli(&["run", "-e", src]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(
        out.stdout,
        b"6\n5\n7\n8\n10\n10\n12\n11\n12\n20\n21\n7\n10\n8\n12\n"
    );
    for (prefix, domain, formal, actual) in [
        ("", "int", "true", "3"),
        ("", "bool", "(false)", "true"),
        ("enum color=red|blue\nuse color::*\n", "int", "(red)", "3"),
    ] {
        let source = format!(
            "{prefix}role Read 'r:\n    our r.peek: {domain} -> int\nimpl Read int:\n    our r.peek {formal} = r\nsay: (7).peek({actual})"
        );
        let out = cli(&["run", "-e", &source]);
        assert!(
            !out.status.success() && out.stdout.is_empty(),
            "{source}: {out:?}"
        );
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("Unsupported(IdentifierPattern)"),
            "{source}: {out:?}"
        );
    }
    let bad = src.replace("our r.peek: () -> int", "our r.peek: int -> int");
    let out = cli(&["run", "-e", &bad]);
    assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
}

#[test]
fn self_role_formals_preserve_the_declared_input() {
    let fixture = include_str!("fixtures/self-role-argument.yu");
    let out = cli(&["run", "-e", fixture]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"10\n12\n");
    for formal in ["true", "(false)", "nil"] {
        let bad = fixture.replace("((u))", formal).replace("x+u", "42");
        let out = cli(&["run", "-e", &bad]);
        assert!(
            !out.status.success() && out.stdout.is_empty(),
            "{bad}: {out:?}"
        );
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("Unsupported(IdentifierPattern)"),
            "{bad}: {out:?}"
        );
    }
}

#[test]
fn default_method_formals_are_checked_even_if_overridden() {
    let source = include_str!("fixtures/grouped-role-default.yu");
    let overridden = source.replace("say:", "    our x.ne y = false\nsay:");
    let bad = overridden
        .replace("((b))", "nil")
        .replace("a.eq b", "a.eq nil");
    for flags in [
        &["run"][..],
        #[cfg(feature = "cps-experiment")]
        &["run", "--experimental-cps"][..],
    ] {
        for (src, expected) in [
            (source, "(true, false)\n"),
            (overridden.as_str(), "(false, false)\n"),
        ] {
            let out = cli(&[flags, &["-e", src]].concat());
            assert!(out.status.success(), "{out:?}");
            assert_eq!(out.stdout, expected.as_bytes());
        }
        let out = cli(&[flags, &["-e", &bad]].concat());
        assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("Unsupported(IdentifierPattern)"),
            "{out:?}"
        );
    }
}

#[test]
fn keyed_role_formals_reject_tests_even_in_projection_bodies() {
    let fixture = include_str!("fixtures/keyed-role-argument.yu");
    let out = cli(&["run", "-e", fixture]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"7\n");
    for formal in ["true", "(false)", "nil"] {
        let source = fixture.replace("((i))", formal);
        for bad in [source.clone(), source.replace("say: b[3]", "say 1")] {
            let out = cli(&["run", "-e", &bad]);
            assert!(
                !out.status.success() && out.stdout.is_empty(),
                "{bad}: {out:?}"
            );
            assert!(
                String::from_utf8_lossy(&out.stderr).contains("Unsupported(IdentifierPattern)"),
                "{bad}: {out:?}"
            );
        }
    }
}

#[test]
fn required_record_formal_defaults_are_rejected_without_a_call() {
    let src = include_str!("fixtures/optional-record-formals.yu");
    let out = cli(&["run", "-e", src]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"0\n7\n1\n2\n3\n8\n4\n9\n");
    let root = tempfile::tempdir().unwrap();
    let file = root.path().join("direct.yu");
    for source in [
        "pub f ({a=0}: {a:int})=a",
        "pub f ({a=0}: {a:int})=a\nsay: f {a:3,}",
        r"pub f = \({a=0}: {a:int}) -> a",
        "pub f ({parent:{a=0}}: {parent:{a:int}})=a",
        r"pub f = \(({a=0}, n): ({a:int},int)) -> a",
        "pub f (({a=0}: {a:int}), n)=a\nsay: f ({a:3,},1)",
    ] {
        std::fs::write(&file, source).unwrap();
        let start = source.find("a=0").unwrap();
        let expected = format!("{start}..{}: InconsistentTypes", start + 3);
        for out in [
            cli(&["run", "-e", source]),
            cli(&["check", "--types-full", file.to_str().unwrap()]),
        ] {
            assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
            assert!(
                String::from_utf8_lossy(&out.stderr).contains(&expected),
                "{source}: {out:?}"
            );
        }
    }
}

#[test]
fn dormant_nominal_payload_alternatives_are_source_errors() {
    let valid = include_str!("fixtures/nominal-payload-binding-paths.yu");
    let out = cli(&["run", "-e", valid]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"7\n8\n7\n8\n0\n9\n");
    let root = tempfile::tempdir().unwrap();
    let file = root.path().join("nominal.yu");
    for source in [
        "pub f (x:opt int) = case x: _ -> 0, opt::just (a | b) -> 1",
        "pub f (x:opt int) = case x: opt::just (a | b) -> 1, _ -> 0",
        "say: case (just 2): _ -> 0, opt::just (a | b) -> 1",
    ] {
        std::fs::write(&file, source).unwrap();
        let start = source.find("a | b").unwrap();
        let expected = format!("{start}..{}: AlternativeBindings", start + 5);
        for out in [
            cli(&["run", "-e", source]),
            cli(&["check", "--types-full", file.to_str().unwrap()]),
        ] {
            assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
            assert!(
                String::from_utf8_lossy(&out.stderr).contains(&expected),
                "{source}: {out:?}"
            );
        }
    }
}

#[test]
fn wrapped_result_patterns_use_the_lexically_open_constructors() {
    let source = include_str!("fixtures/wrapped-result-patterns.yu");
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("main.yu");
    let file = path.to_str().unwrap();
    std::fs::write(&path, source).unwrap();
    let checked = cli(&["check", "--types-full", file]);
    assert!(
        checked.status.success() && checked.stderr.is_empty(),
        "{checked:?}"
    );
    let run = cli(&["run", file]);
    assert!(run.status.success() && run.stderr.is_empty(), "{run:?}");
    assert_eq!(run.stdout, b"7\n5\nok 7\n13\n");

    // Leave only the first observation: the ambiguity must be caught at the
    // guard's constructor, independently of any later whole-value binding.
    let before_binding = source.split_once("say: case failed:").unwrap().0;
    let conflict = before_binding.replace("error bad:", "use other::*\nerror bad:");
    std::fs::write(&path, conflict).unwrap();
    for mode in ["check", "run"] {
        let out = cli(&[mode, file]);
        assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("Ambiguous(\"ok\")"),
            "{out:?}"
        );
    }
}

#[test]
fn wrapped_error_result_uses_the_declaration_identity() {
    let source = include_str!("fixtures/wrapped-error-family.yu");
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("main.yu");
    let file = path.to_str().unwrap();
    for (src, expected) in [
        (source.to_owned(), true),
        (
            source.replace(
                "result int origin::bad=origin::bad::wrap",
                "result int other::bad=origin::bad::wrap",
            ),
            false,
        ),
        (
            source.replace(
                "result int origin::bad=origin::bad::wrap: 7",
                "result int origin::bad=origin::bad::wrap: \"x\"",
            ),
            false,
        ),
        (
            source.replace(
                "result int origin::bad=origin::bad::wrap",
                "result int (origin::bad int)=origin::bad::wrap",
            ),
            false,
        ),
        (
            source.replace(
                "result int origin::bad=origin::bad::wrap",
                "result int absent=origin::bad::wrap",
            ),
            false,
        ),
    ] {
        std::fs::write(&path, &src).unwrap();
        for flags in [&["check", "--types-full"][..], &["run"][..]] {
            let output = cli(&[flags, &[file]].concat());
            assert_eq!(
                output.status.success(),
                expected,
                "{src} {flags:?}: {output:?}"
            );
            if expected {
                if flags[0] == "run" {
                    assert_eq!(
                        output.stdout,
                        b"ok 7\nok 8\nok 9\nok 10\nok 11\n19\nok 12\n"
                    );
                }
            } else {
                assert!(output.stdout.is_empty(), "{output:?}");
            }
        }
    }

    // A source range in a separate module must use that module's names.
    std::fs::write(
        dir.path().join("nested.yu"),
        "our error bad:\n    gone\nour inspect(x:result int bad):int=17\n",
    )
    .unwrap();
    let entry = "error bad:\n    gone\nmod nested;\nsay: nested::inspect (nested::bad::wrap: 7)\n";
    for (src, expected) in [
        (entry.to_owned(), true),
        (entry.replace("nested::bad::wrap", "bad::wrap"), false),
    ] {
        std::fs::write(&path, &src).unwrap();
        for flags in [&["check"][..], &["run"][..]] {
            let output = cli(&[flags, &[file]].concat());
            assert_eq!(output.status.success(), expected, "{src}: {output:?}");
            if expected && flags[0] == "run" {
                assert_eq!(output.stdout, b"17\n");
            } else if !expected {
                assert!(output.stdout.is_empty(), "{output:?}");
            }
        }
    }
}

#[cfg(feature = "cps-experiment")]
#[test]
fn wrapped_error_result_root_identity_in_the_cps_subset() {
    // The independent CPS compiler does not yet lower module declarations.
    // Exercise the same success-tag check where both evaluators are defined.
    let header = "error bad:\n    gone\nerror other:\n    gone\n";
    let source = format!(
        "{header}my direct:std::prelude::result int bad=bad::wrap: 7\n\
         my hole:result int _=bad::wrap: 8\n\
         my failed:result int bad=bad::wrap: fail bad::gone\n\
         say direct\nsay hole\nsay: case failed: ok _ -> 0, err _ -> 19"
    );
    let output = cli(&["run", "--experimental-cps", "-e", &source]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"ok 7\nok 8\n19\n");
    for (tail, diagnostic) in [
        (
            "my r:result int other=bad::wrap: 7\nsay r",
            "type shape `bad` is not compatible with required shape `other`",
        ),
        (
            "my r:result int bad=bad::wrap: \"x\"\nsay r",
            "InconsistentTypes",
        ),
        (
            "my r:result int (bad int)=bad::wrap: 7\nsay r",
            "InconsistentTypes",
        ),
        (
            "my r:result int absent=bad::wrap: 7\nsay r",
            "Unknown(\"absent\")",
        ),
    ] {
        let source = format!("{header}{tail}");
        let output = cli(&["run", "--experimental-cps", "-e", &source]);
        assert!(
            !output.status.success() && output.stdout.is_empty(),
            "{output:?}"
        );
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(diagnostic),
            "{source}: {output:?}"
        );
    }

    // The corresponding module/use input is not a language rejection.
    // It is still outside the separately implemented CPS subset.
    let module = "mod o:\n    our error bad:\n        gone\n\
                  use o::bad as q\nmy r:result int _=q::wrap: 7\nsay r";
    let output = cli(&["run", "--experimental-cps", "-e", module]);
    assert!(
        !output.status.success() && output.stdout.is_empty(),
        "{output:?}"
    );
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("outside the experimental CPS subset (Unsupported(ModDeclaration))"),
        "{output:?}"
    );
}

#[test]
fn projected_role_grouping_does_not_make_new_arguments() {
    let fixture = include_str!("fixtures/grouped-projected-role-arguments.yu");
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("main.yu");
    let file = path.to_str().unwrap();
    for flags in [
        &["check"][..],
        &["run"][..],
        #[cfg(feature = "cps-experiment")]
        &["run", "--experimental-cps"][..],
    ] {
        std::fs::write(&path, fixture).unwrap();
        let output = cli(&[flags, &[file]].concat());
        assert!(output.status.success(), "{output:?}");
        if flags[0] == "run" {
            assert_eq!(output.stdout, b"left|right\nfirst|second\n");
        }
        let header = fixture
            .split("my c=carrier")
            .next()
            .unwrap()
            .replace("l + \"|\" + r", "\"done\"");
        for (left, right, cause) in [
            ("true", "r", "RefutableParameter"),
            ("l", "nil", "RefutableParameter"),
            ("((true))", "r", "Unsupported(IdentifierPattern)"),
            ("l", "((nil))", "Unsupported(IdentifierPattern)"),
            ("((l,))", "r", "Unsupported(Pattern)"),
            ("l", "()", "Unsupported(Pattern)"),
            ("l", "((l))", "Duplicate(\"l\")"),
        ] {
            let source = header.replace("((l))", left).replace("((r))", right);
            std::fs::write(&path, &source).unwrap();
            let output = cli(&[flags, &[file]].concat());
            assert!(
                !output.status.success() && output.stdout.is_empty(),
                "{source}: {output:?}"
            );
            assert!(
                String::from_utf8_lossy(&output.stderr).contains(cause),
                "{source}: {output:?}"
            );
        }
    }
}
