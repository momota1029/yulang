//! §2, §4.5. An `enum` belongs to the module that declares it, and its
//! constructors belong to the companion of the same name.
use std::fs;
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

const E: &str = "our enum e:\n    c int\n    z\n";
const OPT: &str = "our enum t 'a:\n    c 'a\n    z\n";

type Files<'a> = &'a [(&'a str, &'a str)];

fn compile(main: &str, files: Files) -> Result<Script, Diagnostic> {
    let root = tempfile::tempdir().unwrap();
    for (name, source) in files {
        fs::write(root.path().join(format!("{name}.yu")), source).unwrap();
    }
    Prelude::standard()
        .unwrap()
        .compile_at(main.into(), Some(&root.path().join("main.yu")), false)
}

fn prints(main: &str, files: Files, expected: &str) {
    let mut output = Vec::new();
    compile(main, files)
        .unwrap_or_else(|e| panic!("{main}: {e:?}"))
        .run(&mut output, 2_000)
        .unwrap();
    assert_eq!(String::from_utf8(output).unwrap(), expected, "{main}");
}

fn refused(main: &str, files: Files) -> Cause {
    match compile(main, files) {
        Ok(_) => panic!("accepted: {main}"),
        Err(e) => e.cause,
    }
}

fn inline(name: &str, body: &str) -> String {
    let body = body.trim_end().replace('\n', "\n    ");
    format!("mod {name}:\n    {body}\n")
}

#[test]
fn a_child_module_sees_an_enum_of_the_modules_around_it() {
    let own = E.replace("our ", "");
    for (child, call, expected) in [
        (
            "our f n = case e::c n:\n    e::c m -> m\n    e::z -> 0",
            "o::f 3",
            "3\n",
        ),
        ("our f(x: e): int = 4", "o::f e::z", "4\n"),
        ("our f(g: e -> int): int = g e::z", "o::f \\x -> 5", "5\n"),
        (
            "our f() = e::z",
            "case o::f():\n    e::z -> 7\n    e::c n -> n",
            "7\n",
        ),
    ] {
        for (header, files) in [
            ("mod o;\n".to_string(), vec![("o", child)]),
            (inline("o", child), vec![]),
        ] {
            // The declaration may come before or after the child.
            prints(&format!("{header}{own}say: {call}"), &files, expected);
            prints(&format!("{own}{header}say: {call}"), &files, expected);
        }
    }
}

#[test]
fn another_module_names_an_enum_by_path_or_by_import() {
    for (header, name) in [
        ("mod o;\n", "o::e"),
        ("mod o;\nuse o::e\n", "e"),
        ("mod o;\nuse o::e as k\n", "k"),
        ("use mod o::*\n", "e"),
    ] {
        let main = format!(
            "{header}my f(x: {name}): int = case x:\n    {name}::c n -> n\n    {name}::z -> 0\n\
             my ap(g: {name} -> int): int = g {name}::z\nmy one(xs: list {name}): int = 1\n\
             say: (f: {name}::c 3, ap \\x -> 6, one [{name}::z])"
        );
        prints(&main, &[("o", E)], "(3, 6, 1)\n");
        refused(
            &format!("{header}my f(x: {name}): int = 1\nsay: f 3"),
            &[("o", E)],
        );
    }
    for header in [
        "mod o;\nuse o::e::*\n",
        "mod o;\nuse o::e\nuse e::*\n",
        "mod o;\nuse e::*\nuse o::e\n",
        "use mod o::*\nuse e::*\n",
    ] {
        let main = format!("{header}say: case c 3:\n    c n -> n\n    z -> 0");
        prints(&main, &[("o", E)], "3\n");
    }
    for (body, files) in [
        ("mod b;\npub use b::e", vec![("b", E)]),
        ("mod b;\npub use b::*", vec![("b", E)]),
    ] {
        let mut files = files.clone();
        files.push(("a", body));
        let main = "mod a;\nsay: case a::e::c 3:\n    a::e::c n -> n\n    a::e::z -> 0";
        prints(main, &files, "3\n");
    }
    // An import with `as` introduces only the new name.
    let cause = refused(
        "mod o;\nuse o::e as k\nsay: case e::z:\n    _ -> 1",
        &[("o", E)],
    );
    assert!(matches!(cause, Cause::Unknown(_)), "{cause:?}");
}

#[test]
fn a_type_argument_follows_the_path_of_an_enum() {
    for (header, name) in [("mod o;\n", "o::t"), ("use mod o::*\n", "t")] {
        let main = format!("{header}my f(x: {name} int): int = 4\nsay: f ({name}::c V)");
        prints(&main.replace('V', "3"), &[("o", OPT)], "4\n");
        refused(&main.replace('V', "true"), &[("o", OPT)]);
    }
    let tree = "our enum t 'a:\n    leaf\n    node 'a (t 'a) (t 'a)
our sum x = case x:\n    t::leaf -> 0\n    t::node v l r -> v + sum l + sum r";
    prints(
        "mod o;\nsay: o::sum (o::t::node 1 (o::t::node 2 o::t::leaf o::t::leaf) o::t::leaf)",
        &[("o", tree)],
        "3\n",
    );
}

#[test]
fn enums_of_the_same_name_in_two_modules_are_different_types() {
    let a = "our enum e derives Eq:\n    p\n    q\nour f(x: e): int = 1";
    let b = "our enum e derives Eq:\n    q\n    p\nour f(x: e): int = case x:\n    e::p -> 2\n    e::q -> 3";
    let files: Files = &[("a", a), ("b", b)];
    prints(
        "mod a;\nmod b;\nsay: (a::f a::e::p, b::f b::e::p, a::e::p == a::e::q, b::e::q == b::e::q)",
        files,
        "(1, 2, false, true)\n",
    );
    for use_site in [
        "a::f b::e::p",
        "a::e::p == b::e::p",
        "case a::e::p:\n    b::e::p -> 1\n    _ -> 2",
    ] {
        refused(&format!("mod a;\nmod b;\nsay: {use_site}"), files);
    }
}

#[test]
fn an_inner_declaration_hides_an_enum_of_the_same_name() {
    let own = E.replace("our ", "");
    for (child, expected) in [
        ("enum e:\n    q\nour f() = case e::q:\n    e::q -> 5", "5\n"),
        (
            "struct e { v: int }\nour g(x: e): int = x.v\nour f() = g (e { v: 6 })",
            "6\n",
        ),
        ("type e = int\nour g(x: e): int = x\nour f() = g 6", "6\n"),
    ] {
        let main = format!("{own}{}say: o::f()", inline("o", child));
        prints(&main, &[], expected);
    }
    let old = format!(
        "{own}{}say: case o::f():\n    _ -> 1",
        inline("o", "enum e:\n    q\nour f() = e::z")
    );
    let cause = refused(&old, &[]);
    assert!(matches!(cause, Cause::Unknown(_)), "{cause:?}");
    // The entry's own declaration is nearer than a glob.
    prints(
        "use mod o::*\nenum e:\n    k\nmy f(x: e): int = 1\nsay: f e::k",
        &[("o", E)],
        "1\n",
    );
}

#[test]
fn a_private_enum_is_not_visible_from_outside_but_its_values_are() {
    let child = "my enum e:\n    z\nour v = e::z\nour g(x: e): int = 4";
    let files: Files = &[("a", child)];
    prints("mod a;\nsay: a::g a::v", files, "4\n");
    for main in [
        "mod a;\nsay: case a::e::z:\n    _ -> 1",
        "mod a;\nsay: case a::v:\n    a::e::z -> 1",
        "mod a;\nmy f(x: a::e): int = 1\nsay 1",
        "mod a;\nuse a::e\nsay 1",
        "mod a;\nuse a::e::*\nsay 1",
        "use mod a::*\nsay: case e::z:\n    _ -> 1",
    ] {
        refused(main, files);
    }
}

#[test]
fn two_globs_with_the_same_enum_name_are_ambiguous_only_at_a_use() {
    let files: Files = &[("a", E), ("b", E)];
    let globs = "use mod a::*\nuse mod b::*\n";
    prints(&format!("{globs}say 1"), files, "1\n");
    for body in [
        "say: case e::z:\n    _ -> 1",
        "say: case a::e::z:\n    e::z -> 1\n    _ -> 2",
        "my f(x: e): int = 1\nsay 1",
        "use a::e::*\nuse b::e::*\nsay: case z:\n    _ -> 1",
    ] {
        let cause = refused(&format!("{globs}{body}"), files);
        assert!(matches!(cause, Cause::Ambiguous(_)), "{body}: {cause:?}");
    }
}

#[test]
fn a_module_of_the_same_name_joins_the_companion() {
    let own = E.replace("our ", "");
    prints(
        &format!(
            "mod e:\n    our q = 1\n{own}use e::*\nsay e::q\nsay q\nsay: case c 3:\n    e::c n -> n\n    z -> 0"
        ),
        &[],
        "1\n1\n3\n",
    );
    prints(
        "mod o;\nsay o::e::q\nsay: case o::e::z:\n    o::e::z -> 2\n    o::e::c n -> n",
        &[("o", &format!("our mod e:\n    our q = 1\n{E}"))],
        "1\n2\n",
    );
}

#[test]
fn an_enum_shares_its_name_with_a_private_value_but_not_twice_as_a_type() {
    let own = E.replace("our ", "");
    prints(
        &format!("mod o;\n{own}my e = 5\nsay e\nsay: case e::c 2:\n    e::c n -> n\n    e::z -> 0"),
        &[("o", "our q = 1")],
        "5\n2\n",
    );
    for (main, child) in [
        ("mod o;\nsay 1".to_string(), format!("{E}enum e:\n    k")),
        (format!("mod o;\n{own}{own}say 1"), "our q = 1".to_string()),
        (format!("mod o;\nuse o::e\n{own}say 1"), E.to_string()),
        ("mod o;\nsay 1".to_string(), format!("{E}our e = 1")),
    ] {
        let cause = refused(&main, &[("o", &child)]);
        assert!(matches!(cause, Cause::Duplicate(_)), "{main}: {cause:?}");
    }
}

#[test]
fn a_test_module_uses_an_enum_of_another_file() {
    let main = "mod o;\nmy g x = case x:\n    o::e::c n -> n\n    o::e::z -> 0
mod test:\n    use band::o::e\n    my t() = assert_eq (g e::z) 0\nsay: g: o::e::c 3";
    prints(main, &[("o", E)], "3\n");
}

#[test]
fn an_error_of_the_entry_is_raised_in_a_child_module() {
    let child = "our f() = fail bad::oops 3";
    for (header, files) in [
        ("mod o;\n".to_string(), vec![("o", child)]),
        (inline("o", child), vec![]),
    ] {
        prints(
            &format!(
                "{header}error bad:\n    oops int\nsay: catch o::f():\n    bad::oops n, _ -> n"
            ),
            &files,
            "3\n",
        );
    }
}

#[test]
fn payload_type_names_are_resolved_in_the_defining_module() {
    let main = "mod o;\nsay 1";
    let unknown = "my missing=7\nour enum e:\n    c missing";
    let issue = compile(main, &[("o", unknown)]).err().unwrap();
    assert_eq!(issue.cause, Cause::Unknown("missing".into()));
    let start = unknown.rfind("missing").unwrap();
    assert_eq!(issue.range, start..start + 7);
    assert_eq!(
        issue.source.as_deref().and_then(|p| p.file_name()).unwrap(),
        "o.yu"
    );
    let foreign = "our enum e:\n    c hidden";
    let issue = compile(
        "mod o;\nmod p;\nsay 1",
        &[("o", "my struct hidden {n:int}"), ("p", foreign)],
    )
    .err()
    .unwrap();
    assert_eq!(issue.cause, Cause::Unknown("hidden".into()));
    let start = foreign.find("hidden").unwrap();
    assert_eq!(issue.range, start..start + "hidden".len());
    assert_eq!(
        issue.source.as_deref().and_then(|p| p.file_name()).unwrap(),
        "p.yu"
    );
    for child in [
        "my struct t {n:int}\nour enum e:\n    c t",
        "our enum e:\n    c t\nmy struct t {n:int}",
        "my type t=int\nour enum e:\n    c list t",
        "our enum t:\n    c t\n    z",
    ] {
        prints(main, &[("o", child)], "1\n");
    }
    prints(
        "mod o;\nsay: case o::e::c 7:\n    o::e::c n -> n",
        &[("o", "my type t=int\nour enum e:\n    c t")],
        "7\n",
    );
}
