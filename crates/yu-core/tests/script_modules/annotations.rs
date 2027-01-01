//! §2. A type name in an annotation denotes the declaration that the
//! module of the annotation sees, also inside an arrow and a list.
use std::fs;
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

const BOX: &str = "our struct b { w: int }
our mb n = b { w: n }
our gw(x: b): int = x.w
";

fn compile(main: &str, child: Option<&str>) -> Result<Script, Diagnostic> {
    let root = tempfile::tempdir().unwrap();
    if let Some(child) = child {
        fs::write(root.path().join("s.yu"), child).unwrap();
    }
    Prelude::standard()
        .unwrap()
        .compile_at(main.into(), Some(&root.path().join("main.yu")), false)
}

fn prints(main: &str, child: Option<&str>, expected: &str) {
    let mut output = Vec::new();
    compile(main, child)
        .unwrap_or_else(|e| panic!("{main}: {e:?}"))
        .run(&mut output, 200)
        .unwrap();
    assert_eq!(String::from_utf8(output).unwrap(), expected, "{main}");
}

fn refused(main: &str, child: Option<&str>) -> Diagnostic {
    match compile(main, child) {
        Ok(_) => panic!("accepted: {main}"),
        Err(e) => e,
    }
}

fn flat(child: &str) -> String {
    child.replace("our struct", "struct").replace("our ", "my ")
}

#[test]
fn arrows_and_lists_accept_an_imported_structure() {
    // `T` stands for the type as the importing module writes it.
    for (body, expected) in [
        ("my ap(g: int -> T): int = (g 3).w\nsay: ap mb", "3\n"),
        ("my ap(g: T -> int): int = g (mb 3)\nsay: ap gw", "3\n"),
        (
            "my ap(g: T -> T): int = (g (mb 3)).w\nsay: ap \\x -> x",
            "3\n",
        ),
        ("my ap(g: int -> [_] T): int = (g 3).w\nsay: ap mb", "3\n"),
        ("my ap = \\(g: int -> T) -> (g 3).w\nsay: ap mb", "3\n"),
        (
            "struct h { f: int -> T }\nmy x = h { f: mb }\nsay: (x.f 3).w",
            "3\n",
        ),
        (
            "struct h { f: T -> int }\nmy x = h { f: gw }\nsay: x.f (mb 3)",
            "3\n",
        ),
        ("my f(x: list T): int = x[0].w\nsay: f [mb 3]", "3\n"),
        ("my f(x: list (T)): int = x[0].w\nsay: f [mb 3]", "3\n"),
        (
            "my f(x: list (T, int)): int = x[0].0.w\nsay: f [(mb 3, 1)]",
            "3\n",
        ),
        (
            "my f(x: list (list T)): int = x[0][0].w\nsay: f [[mb 3]]",
            "3\n",
        ),
        (
            "my l: list T = [mb 1, mb 2]\nsay: l.map \\x -> x.w",
            "[1, 2]\n",
        ),
        (
            "struct h { l: list T }\nmy x = h { l: [mb 3] }\nsay: x.l[0].w",
            "3\n",
        ),
    ] {
        let bare = body.replace('T', "b");
        prints(&format!("{}{bare}", flat(BOX)), None, expected);
        prints(&format!("use mod s::*\n{bare}"), Some(BOX), expected);
        prints(
            &format!("use mod s::{{b, mb, gw}}\n{bare}"),
            Some(BOX),
            expected,
        );
        prints(
            &format!("use mod s::{{b as c, mb, gw}}\n{}", body.replace('T', "c")),
            Some(BOX),
            expected,
        );
        prints(
            &format!("mod s;\nuse s::{{mb, gw}}\n{}", body.replace('T', "s::b")),
            Some(BOX),
            expected,
        );
    }
}

#[test]
fn a_recursive_structure_keeps_its_list_of_children_when_imported() {
    let tree = "our struct t { v: int, kids: list t }
our leaf(n: int): t = t { v: n, kids: [] }
";
    for body in [
        "my f(x: t): int = x.v\nsay: f: leaf 3",
        "my f(x: list t): int = case x:\n    [] -> 0\n    [y, ..ys] -> y.v\nsay: f [leaf 3]",
        "my f(x: list t): int = 3\nmy p = t { v: 1, kids: [leaf 4] }\nsay: f p.kids",
        "my f(x: list t): int = 3\nsay: f []",
        "my f(g: int -> t): int = (g 3).v\nsay: f leaf",
    ] {
        prints(&format!("{}{body}", flat(tree)), None, "3\n");
        prints(&format!("use mod s::*\n{body}"), Some(tree), "3\n");
    }
}

#[test]
fn an_alias_at_an_arrow_input_does_not_depend_on_linking() {
    for body in [
        "type num = int\nmy f(g: num -> num): int = g 4\nsay: f \\n -> n + 1",
        "type num = int\nmy f(g: num -> int): int = g 4\nsay: f \\n -> n + 1",
    ] {
        prints(body, None, "5\n");
        prints(&format!("use mod s::*\n{body}"), Some(BOX), "5\n");
    }
}

#[test]
fn repeated_formals_keep_their_declaring_module_and_current_argument() {
    let src = r#"mod a:
    pub struct item {n: int}
    pub read(x: item) = x.n
mod b:
    pub struct item {s: str}
    pub read(x: item) = x.s
my both x y = (a::read x, b::read y, a::read x, b::read y)
my one = a::item {n: 1}
my two = b::item {s: "b"}
both one two"#;
    let script = compile(src, None).unwrap();
    assert_eq!(
        script.run(&mut Vec::new(), 64).unwrap(),
        [r#"(1, "b", 1, "b")"#]
    );

    let bad = src.replace("a::read x, b::read y)", "a::read y, b::read x)");
    let err = compile(&bad, None).err().unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
    let at = bad.find("y, b::read x").unwrap();
    assert_eq!(err.range, at..at + 1);
}

// Each annotation is in `s`, and the entry declares another `b`.
#[test]
fn a_structure_of_the_same_name_in_another_module_is_a_different_type() {
    for (decl, call) in [
        ("our f(x: list b): int = 1", "s::f [V]"),
        ("our f(x: list (list b)): int = 1", "s::f [[V]]"),
        ("our f(x: list (b, int)): int = 1", "s::f [(V, 1)]"),
        ("our f(x: array b): int = 1", "s::f [V]"),
        ("our f(x: opt (list b)): int = 1", "s::f (opt::just [V])"),
        ("our f(x: list (opt b)): int = 1", "s::f [opt::just (V)]"),
        (
            "our f(g: int -> b): int =\n    my y = g 1\n    1",
            "s::f \\n -> V",
        ),
        (
            "our struct h { v: int -> b }\nour f(x: h): int = 1",
            "s::f (s::h { v: \\n -> V })",
        ),
        (
            "our struct h { v: list b }\nour f(x: h): int = 1",
            "s::f (s::h { v: [V] })",
        ),
    ] {
        let child = format!("{BOX}{decl}\n");
        let inline = format!("mod s:\n    {}\n", child.trim_end().replace('\n', "\n    "));
        for (header, child) in [("mod s;\n", Some(child.as_str())), (inline.as_str(), None)] {
            let main = format!("{header}struct b {{ z: str }}\nsay: {call}");
            prints(&main.replace('V', "s::mb 3"), child, "1\n");
            refused(&main.replace('V', "b { z: \"x\" }"), child);
        }
    }
    let child = format!("{BOX}our f(g: b -> int): int = g: mb 3\n");
    let main = "mod s;\nstruct b { z: str }\nsay: s::f ";
    prints(&format!("{main}s::gw"), Some(&child), "3\n");
    refused(&format!("{main}\\(x: b) -> 1"), Some(&child));
    // The entry's own declaration is nearer than an import of a rename.
    prints(
        "use mod s::{b as c, mb}\nstruct b { z: str }\nmy f(x: list b): int = 1\n\
         my h(g: int -> c): int = (g 2).w\nmy k(g: int -> b): str = (g 2).z\n\
         say: (f [b { z: \"x\" }], h mb, k \\n -> b { z: \"y\" })",
        Some(BOX),
        "(1, 2, y)\n",
    );
}

#[test]
fn an_unsupported_arrow_of_another_file_names_its_file() {
    for decl in [
        "our f(g: int -> b -> b): int = 3",
        "our f(g: (b, int) -> int): int = 3",
    ] {
        let child = format!("{BOX}{decl}\n");
        let issue = refused("use mod s::*\nsay: f 3", Some(&child));
        assert!(matches!(issue.cause, Cause::Unsupported(_)), "{issue:?}");
        let file = issue
            .source
            .as_ref()
            .unwrap_or_else(|| panic!("{decl}: {issue:?}"));
        assert_eq!(file.file_name().unwrap(), "s.yu");
        assert!(issue.range.start >= BOX.len() && issue.range.end <= child.len());
    }
}

// The body never calls `g`, or only passes it on.
#[test]
fn an_uncalled_function_returns_its_declared_type() {
    let decls = "our struct b { w: int }
our mb n = b { w: n }
our struct c { z: int }
our mc n = c { z: n }
";
    for call in ["1", "if 1 == 2: (g 3).w else: 1", "pass g"] {
        for (value, accepted) in [
            ("mb", true),
            ("\\n -> mb n", true),
            ("\\n -> n", false),
            ("mc", false),
        ] {
            let body = format!(
                "my pass(h: int -> T): int = 1\nmy ap(g: int -> T): int = {call}\nsay: ap {value}"
            );
            for (main, child) in [
                (format!("{}{}", flat(decls), body.replace('T', "b")), None),
                (
                    format!("use mod s::*\n{}", body.replace('T', "b")),
                    Some(decls),
                ),
                (
                    format!("use mod s::{{mb, mc}}\n{}", body.replace('T', "s::b")),
                    Some(decls),
                ),
            ] {
                if accepted {
                    prints(&main, child, "1\n");
                } else {
                    refused(&main, child);
                }
            }
        }
    }
    let enums = "enum e { p, q int }\nenum k { r }\nmy ap(g: int -> e): int = 1\nsay: ap ";
    prints(&format!("{enums}e::q"), None, "1\n");
    for value in ["\\n -> n", "\\n -> k::r"] {
        refused(&format!("{enums}{value}"), None);
    }
}

#[test]
fn an_unknown_name_inside_an_arrow_is_reported_without_a_call() {
    for arrow in [
        "missing -> int",
        "int -> missing",
        "int -> [_] missing",
        "int -> list missing",
        "(int -> missing)",
    ] {
        for decl in [
            format!("our f(g: {arrow}): int = 1"),
            format!("our f = \\(g: {arrow}) -> 1"),
        ] {
            let issue = refused(&format!("{decl}\nsay: 1"), None);
            assert_eq!(issue.cause, Cause::Unknown("missing".into()), "{decl}");
            assert_eq!(&decl[issue.range.clone()], "missing", "{decl}");
            let issue = refused("mod s;\nsay: 1", Some(&decl));
            assert_eq!(issue.cause, Cause::Unknown("missing".into()), "{decl}");
            let file = issue.source.as_ref().unwrap();
            assert_eq!(file.file_name().unwrap(), "s.yu");
        }
    }
    // §2.3. A child is inside its parent, but a sibling is not opened.
    let child = "our f(g: int -> b): int = (g 3).w";
    prints(
        &format!("mod s;\n{}say: s::f mb", flat(BOX)),
        Some(child),
        "3\n",
    );
    let sibling = BOX.trim_end().replace('\n', "\n    ");
    let issue = refused(
        &format!("mod t:\n    {sibling}\nmod s;\nsay: 1"),
        Some(child),
    );
    assert_eq!(issue.cause, Cause::Unknown("b".into()));
}

// A deferred compound endpoint still contains written type names. Check
// them at their original declaration, without elaborating the endpoint.
#[test]
fn compound_arrow_endpoints_check_their_written_type_names() {
    for arrow in [
        "(missing, int) -> int",
        "(int, missing) -> int",
        "int -> (int, missing)",
        "(int -> missing) -> int",
        "(missing -> int) -> int",
        "int -> { x: missing }",
        "{ x: missing } -> int",
        "int -> { x?: missing }",
        "int -> list (missing, int)",
        "list missing -> int",
        "list (missing, int) -> int",
        "(list missing) -> int",
        "int -> [_] (missing, int)",
    ] {
        for decl in [
            format!("our f(g: {arrow}): int = 1"),
            format!("our f = \\(g: {arrow}) -> 1"),
        ] {
            let source = format!("{decl}\nsay 1");
            let issue = refused(&source, None);
            assert_eq!(issue.cause, Cause::Unknown("missing".into()), "{decl}");
            assert_eq!(&source[issue.range], "missing", "{decl}");
            let issue = refused("mod s;\nsay 1", Some(&decl));
            assert_eq!(issue.cause, Cause::Unknown("missing".into()), "{decl}");
            assert_eq!(&decl[issue.range], "missing", "{decl}");
            assert_eq!(issue.source.as_ref().unwrap().file_name().unwrap(), "s.yu");
        }
    }
    for source in [
        "our p()={my g(f:(missing,int)->int)=1;2}\nsay 3",
        "our p()={my g=\\(f:int->(int,missing))->1;2}\nsay 3",
        "my missing=10\nour f(g: (missing,int) -> int): int = 1\nsay 1",
    ] {
        let issue = refused(source, None);
        assert_eq!(issue.cause, Cause::Unknown("missing".into()), "{source}");
        assert_eq!(&source[issue.range.clone()], "missing", "{source}");
        assert_eq!(issue.range.start, source.rfind("missing").unwrap());
    }
}

#[test]
fn compound_arrow_name_check_leaves_known_endpoints_and_rows_deferred() {
    for source in [
        "our f(g: (int, 'a) -> 'a): int = 1\nsay 1",
        "our f(g: int -> ['e] (int, 'a)): int = 1\nsay 1",
        "our f(g: int -> [_] (int, int)): int = 1\nsay 1",
        "act ask:\n    our get: () -> int\nour f(g: int -> [ask] (int, int)): int = 1\nsay 1",
        "our f(g: int -> (list int, { x: int })): int = 1\nsay 1",
        "our f(g: int -> { missing: int }): int = 1\nsay 1",
        "our f(g: (int -> int) -> int): int = 1\nsay 1",
        "our f(g: list (int,int) -> int): int = 1\nsay 1",
        "struct b { w:int }\nour f(g: (b,int) -> b): int = 1\nsay 1",
        "type num = int\nour f(g: { x: num } -> (num, int)): int = 1\nsay 1",
    ] {
        prints(source, None, "1\n");
    }
    prints(
        "use mod s::{b as c}\nour f(g: (c,int) -> { x: c }): int = 1\nsay 1",
        Some(BOX),
        "1\n",
    );
    prints(
        "mod s;\nour f(g: (s::b,int) -> { x: s::b }): int = 1\nsay 1",
        Some(BOX),
        "1\n",
    );
    let child = "our f(g: (b,int) -> { x: b }): int = 1";
    prints(&format!("mod s;\n{}say 1", flat(BOX)), Some(child), "1\n");
    let sibling = BOX.trim_end().replace('\n', "\n    ");
    let issue = refused(
        &format!("mod t:\n    {sibling}\nmod s;\nsay 1"),
        Some(child),
    );
    assert_eq!(issue.cause, Cause::Unknown("b".into()));
    assert_eq!(&child[issue.range], "b");
    assert_eq!(issue.source.as_ref().unwrap().file_name().unwrap(), "s.yu");
}

#[test]
fn direct_value_arguments_resolve_written_names_at_the_annotation() {
    let shape = "struct box 'a {v:'a}\n";
    for body in [
        "our f(x:box missing_type)=7",
        "our f(x:box ((missing_type int)))=7",
        "our f(x)=x as box missing_type",
        "our f(x)=x as box (missing_type int)",
        "our f(x)=x as box (absent::t)",
        "our f((x:box (absent::t), y))=7",
        r"our f = \(x:box (absent::t)) -> 7",
        "our f(x)=x as box (std::control::var::missing_type)",
        "our f(x:box (list missing_type))=7",
        "our f(x)=x as box (list missing_type)",
        "our f(x:box (array missing_type))=7",
        "our f(x:box (box missing_type))=7",
        "our f(x:box (int,missing_type))=7",
        "our f(x:box {a?:int,a:missing_type})=7",
        "our f(x)=x as box (list (absent::t))",
        "our f(x)=x as box (list (std::control::var::missing_type))",
        "our f((x:box (list missing_type),y))=7",
        r"our f=\(x:box (list missing_type))->7",
    ] {
        let file = format!("{shape}{body}\nsay 3");
        let (bad, site) = if body.contains("absent::t") {
            ("absent", "absent::t")
        } else if body.contains("::missing_type") {
            ("missing_type", "::missing_type")
        } else {
            ("missing_type", "missing_type")
        };
        for (main, child) in [
            (file.as_str(), None),
            ("mod s;\nsay 3", Some(file.as_str())),
        ] {
            let issue = refused(main, child);
            assert_eq!(issue.cause, Cause::Unknown(bad.into()), "{body}");
            assert_eq!(file[issue.range.clone()].trim(), site, "{body}");
            if child.is_some() {
                assert_eq!(issue.source.unwrap().file_name().unwrap(), "s.yu");
            }
        }
    }
    for shadow in [
        "struct list 'a {v:'a}\nour f(x:list (missing_type int))=7",
        "struct array 'a {v:'a}\nour f(x:array (missing_type int))=7",
        "struct list 'a {v:'a}\nour f(x)=x as list (missing_type int)",
    ] {
        for (main, child) in [(shadow, None), ("mod s;\nsay 3", Some(shadow))] {
            let issue = refused(main, child);
            assert_eq!(issue.cause, Cause::Unknown("missing_type".into()));
            assert_eq!(&shadow[issue.range], "missing_type");
            if child.is_some() {
                assert_eq!(issue.source.unwrap().file_name().unwrap(), "s.yu");
            }
        }
    }
    for main in [
        "mod s;\nour f(x:s::box missing_type)=7\nsay 3",
        "use mod s::{box as cell}\nour f(x:cell missing_type)=7\nsay 3",
        "use mod s::{box as list}\nour f(x:list (missing_type int))=7\nsay 3",
        "mod s;\nour f(x:s::box (list missing_type))=7\nsay 3",
        "use mod s::{box as cell}\nour f(x:cell (list missing_type))=7\nsay 3",
        "use mod s::{box as list}\nstruct box 'a {v:'a}\nour f(x:box (list missing_type))=7\nsay 3",
    ] {
        let issue = refused(main, Some("pub struct box 'a {v:'a}"));
        assert_eq!(issue.cause, Cause::Unknown("missing_type".into()), "{main}");
        assert_eq!(&main[issue.range], "missing_type");
    }
}

#[test]
fn nested_value_names_follow_resolved_and_visible_arguments() {
    let shape = "struct box 'a {v:'a}\n";
    for (before, body) in [
        (
            "struct list 'a {v:'a}\n",
            "our f(x:box (list missing_type))=7",
        ),
        (
            "struct array 'a {v:'a}\n",
            "our f(x:box (array missing_type))=7",
        ),
    ] {
        let file = format!("{before}{shape}{body}\nsay 3");
        for (main, child) in [
            (file.as_str(), None),
            ("mod s;\nsay 3", Some(file.as_str())),
        ] {
            let issue = refused(main, child);
            assert_eq!(issue.cause, Cause::Unknown("missing_type".into()));
            assert_eq!(&file[issue.range], "missing_type");
        }
    }
    for (before, body) in [
        ("", "our f(x:box (list (list int)))=7"),
        ("", "our f(x:box (list 'a))=7"),
        ("", "our f(x:box (list _))=7"),
        ("", "our f(x:box (int,bool))=7"),
        ("", "our f(x:box {a:int,a:missing_type})=7"),
        ("", "our f(x)=x as box {a:int,a:missing_type}"),
        ("", "our f(x:box (ref 'e int),y:()->['e] int)=7"),
        (
            "struct list 'e {f:()->['e] int}\n",
            "our f(x:box (list 'e),y:()->['e] int)=7",
        ),
        (
            "struct spare 'h 'a {v:'a}\n",
            "our f(x:box (spare int int))=7",
        ),
        (
            "struct wrap 'h 'a {v:'h 'a}\n",
            "our f(x:box (wrap list int))=7",
        ),
        ("type seq 'a=list 'a\n", "our f(x:box (seq int))=7"),
        (
            "mod owner:\n    pub type item=int\n",
            "our f(x:box (list (owner::item)))=7",
        ),
    ] {
        let file = format!("{before}{shape}{body}");
        prints(&format!("{file}\nsay 3"), None, "3\n");
        prints("mod s;\nsay 3", Some(&file), "3\n");
    }
    // Spec 4.2 gives a parameter that no field uses the kind Type.
    let file =
        format!("struct spare 'h 'a {{v:'a}}\n{shape}our f(x:box (spare list int))=7\nsay 3");
    for (main, child) in [
        (file.as_str(), None),
        ("mod s;\nsay 3", Some(file.as_str())),
    ] {
        let issue = refused(main, child);
        assert_eq!(&file[issue.range], "list");
        let Cause::InconsistentKinds {
            expected, actual, ..
        } = issue.cause
        else {
            panic!("{:?}", issue.cause);
        };
        assert_eq!((&*expected, &*actual), ("Type", "(Type -> Type)"));
    }
}

#[test]
fn a_wrong_number_of_type_arguments_is_explained() {
    let box_type = "pub struct box 'a {v:'a}\n";
    for (body, at, hint) in [
        (
            "our f(x: list)=7",
            "list",
            "`list` takes 1 type argument, but none are written here.",
        ),
        (
            "our f(x: int int)=7",
            "int int",
            "`int` takes no type arguments, but 1 is written here.",
        ),
        (
            "our f(x: box int int)=7",
            "box int int",
            "`box` takes 1 type argument, but 2 are written here.",
        ),
    ] {
        let file = format!("{box_type}{body}\nsay 3");
        for (main, child) in [
            (file.as_str(), None),
            ("mod s;\nsay 3", Some(file.as_str())),
        ] {
            let issue = refused(main, child);
            assert_eq!(issue.cause, Cause::Arity);
            assert_eq!(issue.unsupported_hint().as_deref(), Some(hint));
            assert_eq!(&file[issue.range], at);
        }
    }
    let issue = refused("mod s;\nour f(x: s::box)=7\nsay 3", Some(box_type));
    assert_eq!(
        issue.unsupported_hint().as_deref(),
        Some("`s::box` takes 1 type argument, but none are written here.")
    );
}

#[test]
fn nominal_sequence_arguments_keep_the_alias_declaration_scope() {
    let child = "pub struct box 'a {v:'a}\npub type items=array int\n";
    for (import, annotation, constructor) in [
        ("mod s;", "s::box (s::items)", "s::box"),
        (
            "use mod s::{box as cell, items as data}",
            "cell data",
            "cell",
        ),
    ] {
        let source = format!(
            "{import}\nmy a:array int=[7]\nour f(x:{annotation})=x.v\nsay:f({constructor} {{v:a}})"
        );
        prints(&source, Some(child), "[7]\n");
        refused(&source.replace("a:array int", "a:list int"), Some(child));
        prints(
            &source.replace("a:array int", "a:list int"),
            Some(&child.replace("items=array int", "items=list int")),
            "[7]\n",
        );
    }
}

#[test]
fn direct_value_arguments_share_callable_kind_witnesses() {
    for (name, args, earlier, later) in [
        ("box", "x:box 'e,y:()->['e] int", "Type", "Row"),
        ("box", "y:()->['e] int,x:box ('e)", "Row", "Type"),
        ("list", "x:list 'e,y:()->['e] int", "Type", "Row"),
    ] {
        let child = format!("struct {name} 'a {{v:'a}}\nour f({args})=7");
        let sites: Vec<_> = child.match_indices("'e").map(|(i, _)| i..i + 2).collect();
        for (main, linked) in [
            (child.as_str(), None),
            ("mod s;\nsay 3", Some(child.as_str())),
        ] {
            let issue = refused(main, linked);
            assert_eq!(
                issue.cause,
                Cause::InconsistentKinds {
                    expected: later.into(),
                    actual: earlier.into(),
                    first: sites[0].clone()
                },
                "{args}"
            );
            assert_eq!(issue.range, sites[1]);
        }
    }
    prints(
        "struct box 'a {v:'a}\nour f(x:box 'a,y:()->['e] int)=7\nsay 3",
        None,
        "3\n",
    );
    prints(
        "struct box 'a {v:'a}\nour f(x:box int)=x.v\nsay: f (box {v:7})",
        None,
        "7\n",
    );
    // The unused first formal has no direct field witness.
    prints(
        "struct spare 'x 'a {v:'a}\nour f(x:spare int int)=7\nsay 3",
        None,
        "3\n",
    );
}

#[test]
fn unused_struct_kind_witness_follows_the_resolved_declaration() {
    let phantom = "struct spare 'h 'b {v:'b}";
    let with_row = "struct spare 'h 'b {v:'b,f:()->['h] int}";
    for (local, imported, bad_name, good_name) in [
        (phantom, with_row, "spare", "cell"),
        (with_row, phantom, "cell", "spare"),
    ] {
        let child = format!("pub {imported}");
        let source = |name| {
            format!(
                "use mod s::{{spare as cell}}\n{local}\nour hold(x:{name} 'e int,f:()->['e] int)=7\nsay 3"
            )
        };
        let bad = source(bad_name);
        let issue = refused(&bad, Some(&child));
        let first = bad.find("'e").unwrap();
        let second = bad.rfind("'e").unwrap();
        assert_eq!(
            issue.cause,
            Cause::InconsistentKinds {
                expected: "Row".into(),
                actual: "Type".into(),
                first: first..first + 2,
            }
        );
        assert_eq!(issue.range, second..second + 2);
        prints(&source(good_name), Some(&child), "3\n");
    }
}

#[test]
fn field_kind_witnesses_follow_a_renamed_import_not_the_local_homonym() {
    let child = "pub struct payload 'b {v:list 'b}";
    let source = |name| {
        format!(
            "use mod s::{{payload as cell}}\nstruct payload 'b {{f:()->['b] int}}\nour hold(x:{name} 'e,f:()->['e] int)=7\nsay 3"
        )
    };
    let bad = source("cell");
    let issue = refused(&bad, Some(child));
    let first = bad.find("'e").unwrap();
    let second = bad.rfind("'e").unwrap();
    assert_eq!(
        issue.cause,
        Cause::InconsistentKinds {
            expected: "Row".into(),
            actual: "Type".into(),
            first: first..first + 2,
        }
    );
    assert_eq!(issue.range, second..second + 2);
    prints(&source("payload"), Some(child), "3\n");
}

#[test]
fn direct_value_arguments_result_and_qualified_aliases() {
    let source = "struct box 'a {v:'a}\nour f(x:()->['e] int):box 'e=7";
    let sites: Vec<_> = source.match_indices("'e").map(|(i, _)| i..i + 2).collect();
    let issue = refused(source, None);
    assert_eq!(
        issue.cause,
        Cause::InconsistentKinds {
            expected: "Type".into(),
            actual: "Row".into(),
            first: sites[0].clone()
        }
    );
    assert_eq!(issue.range, sites[1]);
    for declaration in [
        "our f(x:box (owner::item))=7",
        "our f(x)=x as box (owner::item)",
        r"our f = \(x:box (owner::item)) -> 7",
    ] {
        let source = format!(
            "mod owner:\n    pub type item=int\nstruct box 'a {{v:'a}}\n{declaration}\nsay 3"
        );
        prints(&source, None, "3\n");
    }
}

const PLACES: [&str; 14] = [
    "our f(x: T) = 7",
    "our f = \\(x: T) -> 7",
    "our f() =\n    my g = \\(x: T) -> 7\n    1",
    "our f() =\n    my g(x: T) = 7\n    1",
    "our f(x: list (T)) = 7",
    "our f(x: (T, int)) = 7",
    "our f(x: {a: T, b: int}) = 7",
    "our f(x: (T) -> int) = 7",
    "our f(x: int -> T) = 7",
    "struct h {r: T}",
    "struct h {r: int} with:\n    our q.m(x: T) = 7",
    "enum e = tag (T) | wait",
    "enum e {tag {r: T}, wait}",
    "act a:\n    our op: () -> int\n    our h(x: T, y: int) = 7",
];

// §2.1, §4.2. No use of the place is needed to resolve what it names.
#[test]
fn every_written_place_resolves_the_namespace_of_its_type() {
    for (ty, missing) in [
        ("absent::foo", "absent"),
        ("absent::ref _ str", "absent"),
        ("std::nowhere::foo", "std::nowhere"),
        ("std::nowhere::deep::foo", "std::nowhere::deep"),
        ("std::nothing", "std::nothing"),
        ("std::data::list::nothing", "nothing"),
        ("std::data::list::ref _ str", "ref"),
        ("missing", "missing"),
        ("list missing", "missing"),
        ("int -> missing", "missing"),
    ] {
        for place in PLACES {
            let source = place.replace('T', ty);
            let flat = refused(&format!("{source}\nsay 3"), None);
            assert_eq!(flat.cause, Cause::Unknown(missing.into()), "{source}");
            let child = refused("mod s;\nsay 3", Some(&source));
            assert_eq!(child.cause, Cause::Unknown(missing.into()), "{source}");
            assert_eq!(child.source.unwrap().file_name().unwrap(), "s.yu");
            assert_eq!(child.range, flat.range, "{source}");
        }
    }
}

#[test]
fn a_named_type_is_accepted_in_every_written_place() {
    let owner = "struct here {value: int}\nmod owner:\n    pub struct ref 'a {value: 'a}\n    pub struct item {value: int}\n    pub mod inner:\n        pub struct item {value: int}\n";
    for ty in [
        "owner::ref int",
        "owner::item",
        "owner::inner::item",
        "std::prelude::ref _ str",
        "std::control::var::ref _ str",
        "std::prelude::opt int",
        "std::data::opt::opt int",
        "here",
        "list here",
        "int -> here",
    ] {
        for place in PLACES {
            let source = format!("{owner}{}", place.replace('T', ty));
            prints(&format!("{source}\nsay 3"), None, "3\n");
            prints("mod s;\nsay 3", Some(&source), "3\n");
        }
    }
    // A module of the program hides the library of the same name.
    let own = "mod std:\n    pub mod nowhere:\n        pub struct foo {value: int}\n";
    for place in PLACES {
        let source = format!("{own}{}", place.replace('T', "std::nowhere::foo"));
        prints("mod s;\nsay 3", Some(&source), "3\n");
    }
}

#[test]
fn a_missing_type_namespace_is_reported_before_cps_lowering() {
    use yu_core::effect::nominal::syntax::script::cps::Error;
    let lib = Prelude::standard().unwrap();
    for source in [
        "our f = \\(r: absent::ref _ str) -> 7\nsay 3",
        "enum e {tag {r: std::nowhere::foo}, wait}\nsay 3",
        "enum e {tag {r: std::nowhere::foo}, wait}",
    ] {
        let direct = lib.compile_script(source.into()).err().expect(source);
        assert!(matches!(direct.cause, Cause::Unknown(_)), "{source}");
        let Err(Error::Script(cps)) = lib.compile_cps_program_at(source.into(), None) else {
            panic!("accepted: {source}");
        };
        assert_eq!((cps.cause, cps.range), (direct.cause, direct.range));
    }
}

#[test]
fn an_unrelated_structure_cannot_hide_an_ambiguous_nested_annotation() {
    let source = "mod one:
    pub target x = x + 1
mod two:
    pub target x = x + 2
struct unrelated {n: int}
use one::*
use two::*
my unused (xs: list target) = 0
say 1";
    let error = refused(source, None);
    assert_eq!(error.cause, Cause::Ambiguous("target".into()));
    let start = source.rfind("target").unwrap();
    assert_eq!(error.range, start..start + "target".len());
}
