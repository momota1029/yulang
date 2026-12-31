#![cfg(feature = "syntax")]
//! §6.2–4. Companion implementations with two inputs and an associated result.
use yu_core::effect::nominal::syntax::{
    Cause, Diagnostic, Prelude,
    script::{RunError, Script},
};

const ROLE: &str = "role Index 'table 'key:
    type item
    our table.lookup: 'key -> item
";
const RECORD: &str = "struct entry 'a 'b { x: 'a, y: 'b } with:
    impl Index(int, item = 'a):
        our row.lookup _ = row.x
    impl Index bool:
        type item = 'b
        our row.lookup ignored = row.y
";
const VALUE: &str = "my t = entry { x: 7, y: false }
";

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn roots(src: &str) -> Vec<String> {
    compile(src)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .run(&mut Vec::new(), 32)
        .unwrap()
}

fn error(src: &str) -> Diagnostic {
    compile(src)
        .err()
        .unwrap_or_else(|| panic!("accepted {src}"))
}

#[test]
fn attached_impl_example() {
    let src = include_str!("../../../examples/11_attached_impl.yu");
    let mut out = Vec::new();
    compile(src).unwrap().run(&mut out, 32).unwrap();
    assert_eq!(out, b"(10, false)\n");
}

#[test]
fn both_inputs_select_the_projection_before_result_constraints() {
    let program = format!(
        r#"{ROLE}{RECORD}{VALUE}
struct other {{ f: str }} with:
    impl Index int:
        type item = str
        our o.lookup i = o.f
my u = entry {{ x: "hi", y: [1, 2] }}
my read x = x.lookup 1
my v = other {{ f: "another" }}
(read t, t.lookup true, read u, u.lookup false, read v)"#
    );
    assert_eq!(roots(&program), [r#"(7, false, "hi", [1, 2], "another")"#]);
    let bad = format!("{ROLE}{RECORD}{VALUE}my result: int = t.lookup true");
    assert_eq!(error(&bad).cause, Cause::InconsistentTypes);
    let missing = format!("{ROLE}{RECORD}{VALUE}t.lookup \"missing\"");
    assert_eq!(error(&missing).cause, Cause::Unknown("Index".into()));
}

#[test]
fn check_generic_bodies_even_if_the_callers_fields_have_the_same_type() {
    let src = RECORD.replace("row.x", "row.y");
    let bad = format!("{ROLE}{src}my t = entry {{ x: 1, y: 1 }}");
    let e = error(&bad);
    assert_eq!(e.cause, Cause::InconsistentTypes);
    assert_eq!(&bad[e.range], ".y");
    for (from, to) in [
        ("row.lookup ignored", "row.missing ignored"),
        ("type item = 'b", "type unknown = 'b"),
        ("row.y", "row.z"),
        ("our row.lookup ignored = row.y", ""),
        ("type item = 'b", ""),
        ("item = 'a", "wrong = 'a"),
        ("row.y", "ignored.y"),
        ("row.lookup ignored", "row.lookup row"),
    ] {
        let bad = format!("{ROLE}{}", RECORD.replace(from, to));
        assert!(compile(&bad).is_err(), "{bad}");
    }
}

#[test]
fn instance_collisions_surface_at_the_dot_in_either_order() {
    for (a, b) in [("int", "bool"), ("bool", "int")] {
        let record = RECORD.replace(a, b);
        let key = if b == "int" { "0" } else { "false" };
        let src = format!("{ROLE}{record}{VALUE}");
        assert!(compile(&src).is_ok());
        let bad = format!("{src}my x: int = t.lookup {key}");
        let e = error(&bad);
        assert_eq!(e.cause, Cause::Ambiguous("lookup".into()));
        assert_eq!(&bad[e.range], ".lookup");
    }
}

#[test]
fn declarations_are_visible_across_the_file_and_direct_methods_win() {
    assert_eq!(
        roots(&format!("{VALUE}t.lookup true\n{RECORD}{ROLE}")),
        ["false"]
    );
    let direct = format!("{ROLE}{RECORD}    our e.lookup x = 20\n{VALUE}t.lookup true");
    assert_eq!(roots(&direct), ["20"]);
    let default = ROLE.replace("type item", "type item = int");
    let concrete = format!(
        r#"{default}struct point {{ x: int }} with:
    impl Index str:
        our p.lookup _ = p.x
point {{ x: 31 }} .lookup "name""#
    );
    assert_eq!(roots(&concrete), ["31"]);
}

#[test]
fn even_an_ignored_key_runs_once_and_can_abort() {
    let src = format!("{ROLE}{RECORD}{VALUE}my $n = 0\nt.lookup ({{ &n = $n + 1; 3 }})\n$n");
    assert_eq!(roots(&src), ["7", "1"]);
    let table = RECORD.replace("Index(int,", "Index(frac,");
    let src = format!("{ROLE}{table}{VALUE}t.lookup (1 / 0)");
    let exe = compile(&src).unwrap();
    assert!(matches!(
        exe.run(&mut Vec::new(), 32),
        Err(RunError::Abort(_))
    ));
}

#[test]
fn method_locals_carry_both_child_dictionary_requirements() {
    let src = "role Read 'a 'k:
    type item
    our a.read: 'k -> item
struct pair 'h 't { head:'h, tail:'t }
struct leaf { value:int }
impl leaf: Read int:
    type item=int
    our x.read i = x.value+i
impl (pair 'h 't): Read int:
    type item=int
    our x.read i =
        my left = x.head.read i
        my right = x.tail.read i
        left + right
my a=leaf {value:10}
my b=pair {head:a,tail:a}
b.read 1";
    assert_eq!(roots(src), ["22"]);
    for side in ["head", "tail"] {
        let bad = src.replace(&format!("{side}:a"), &format!("{side}:true"));
        assert!(compile(&bad).is_err(), "{bad}");
        assert!(
            Prelude::standard()
                .unwrap()
                .inspect_script(bad.into())
                .is_err()
        );
    }
}

#[test]
fn ordinary_unit_role_arguments_are_irrefutable_at_the_declared_domain() {
    let src = include_str!("fixtures/ordinary-unit-role-argument.yu");
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types, [("call".into(), Some("() -> int".into()))]);
    let mut out = Vec::new();
    script.run(&mut out, 128).unwrap();
    assert_eq!(
        out,
        b"6\n5\n7\n8\n10\n10\n12\n11\n12\n20\n21\n7\n10\n8\n12\n"
    );

    let grouped = "role Read 'r:\n    our r.peek: int -> int\nimpl Read int:\n    our r.peek FORMAL = r + u\nsay: (7).peek(3)";
    for formal in ["u", "(u)", "((u))"] {
        let src = grouped.replace("FORMAL", formal);
        let mut out = Vec::new();
        compile(&src).unwrap().run(&mut out, 128).unwrap();
        assert_eq!(out, b"10\n", "{src}");
    }
    for formal in ["(u,)", "(u as v)", "(u: bool)", "(r)"] {
        let bad = grouped.replace("FORMAL", formal).replace("r + u", "r");
        assert_eq!(
            error(&bad).cause,
            Cause::Unsupported(yu_syntax::SyntaxKind::Pattern),
            "{bad}"
        );
        assert!(
            Prelude::standard()
                .unwrap()
                .inspect_script(bad.into())
                .is_err()
        );
    }

    // These are tests, not irrefutable bindings, even with unused names.
    for (domain, actual) in [("int", "3"), ("bool", "false")] {
        for literal in ["true", "false", "(true)", "((false))"] {
            let source = grouped
                .replace("int -> int", &format!("{domain} -> int"))
                .replace("FORMAL", literal)
                .replace("r + u", "r")
                .replace("peek(3)", &format!("peek({actual})"));
            assert_eq!(
                error(&source).cause,
                Cause::Unsupported(yu_syntax::SyntaxKind::IdentifierPattern),
                "{source}"
            );
        }
    }
    for formal in ["red", "(red)"] {
        let source = format!(
            "enum color=red|blue\nuse color::*\n{}",
            grouped.replace("FORMAL", formal).replace("r + u", "r")
        );
        assert_eq!(
            error(&source).cause,
            Cause::Unsupported(yu_syntax::SyntaxKind::IdentifierPattern),
            "{source}"
        );
    }
    // A bare spelling of a unary constructor still binds the value.
    // So does an ordinary name not imported from a nullary constructor.
    for prefix in [
        "enum color=red|blue",
        "enum color:\n    red int\n    blue\nuse color::*",
    ] {
        let source = format!(
            "{prefix}\n{}",
            grouped
                .replace("FORMAL", "(red)")
                .replace("r + u", "r + red")
        );
        let mut out = Vec::new();
        compile(&source).unwrap().run(&mut out, 128).unwrap();
        assert_eq!(out, b"10\n", "{source}");
    }

    let header = "role Read 'r:\n    our r.peek: () -> int\nimpl Read int:\n    our r.peek () = r";
    assert_eq!(
        error(&format!("{header}\nsay: (7).peek 1")).cause,
        Cause::InconsistentTypes
    );
    for signature in ["int -> int", "(() -> int) -> int"] {
        let bad = header.replace("() -> int", signature);
        assert_eq!(
            error(&bad).cause,
            Cause::Unsupported(yu_syntax::SyntaxKind::Pattern),
            "{bad}"
        );
    }
    for formal in ["r.peek =", "r.peek () _ ="] {
        let bad = header.replace("r.peek () =", formal);
        assert_eq!(error(&bad).cause, Cause::Arity, "{bad}");
    }
    for formal in ["r.peek ((),) =", "r.peek (() as v) ="] {
        let bad = header.replace("r.peek () =", formal);
        assert_eq!(
            error(&bad).cause,
            Cause::Unsupported(yu_syntax::SyntaxKind::Pattern),
            "{bad}"
        );
    }
    let pure = header.replace("() = r", "() = {say r; r}");
    assert_eq!(error(&pure).cause, Cause::UndeclaredEffect("out".into()));
}

#[test]
fn self_role_arguments_are_irrefutable_bindings() {
    let fixture = include_str!("fixtures/self-role-argument.yu");
    for formal in ["u", "(u)", "((u))", "_"] {
        let mut source = fixture.replace("((u))", formal);
        let expected: &[u8] = if formal == "_" {
            source = source.replace("x+u", "x");
            b"7\n8\n"
        } else {
            b"10\n12\n"
        };
        let mut out = Vec::new();
        compile(&source).unwrap().run(&mut out, 128).unwrap();
        assert_eq!(out, expected, "{source}");
    }
    for prefix in [
        "enum color=red|blue",
        "enum color:\n    red int\n    blue\nuse color::*",
    ] {
        let source = format!(
            "{prefix}\n{}",
            fixture.replace("((u))", "(red)").replace("x+u", "x+red")
        );
        let mut out = Vec::new();
        compile(&source).unwrap().run(&mut out, 128).unwrap();
        assert_eq!(out, b"10\n12\n", "{source}");
    }
    for (prefix, formal) in [
        ("", "true"),
        ("", "false"),
        ("", "(true)"),
        ("", "((false))"),
        ("", "nil"),
        ("", "(nil)"),
        ("enum color=red|blue\nuse color::*\n", "red"),
        ("enum color=red|blue\nuse color::*\n", "(red)"),
    ] {
        let bad = format!(
            "{prefix}{}",
            fixture.replace("((u))", formal).replace("x+u", "42")
        );
        assert_eq!(
            error(&bad).cause,
            Cause::Unsupported(yu_syntax::SyntaxKind::IdentifierPattern),
            "{bad}"
        );
    }
    for formal in ["(u,)", "(u as v)", "(u: int)", "(x)", "()"] {
        let bad = fixture.replace("((u))", formal).replace("x+u", "42");
        assert_eq!(
            error(&bad).cause,
            Cause::Unsupported(yu_syntax::SyntaxKind::Pattern),
            "{bad}"
        );
    }
    // A Boolean test is refutable even when it has the correct domain.
    let bad = "role Combine 'a:\n    our a.mix: 'a -> int\nimpl Combine bool:\n    our x.mix true = 42\nsay: (false).mix(false)";
    assert_eq!(
        error(bad).cause,
        Cause::Unsupported(yu_syntax::SyntaxKind::IdentifierPattern)
    );
}

#[test]
fn keyed_role_arguments_are_irrefutable_bindings() {
    let fixture = include_str!("fixtures/keyed-role-argument.yu");
    for formal in ["i", "(i)", "((i))", "_"] {
        let source = fixture.replace("((i))", formal);
        let mut out = Vec::new();
        compile(&source).unwrap().run(&mut out, 128).unwrap();
        assert_eq!(out, b"7\n", "{source}");
    }
    for prefix in [
        "enum color=red|blue\n",
        "enum color:\n    red int\n    blue\nuse color::*\n",
    ] {
        let source = format!("{prefix}{}", fixture.replace("((i))", "(red)"));
        let mut out = Vec::new();
        compile(&source).unwrap().run(&mut out, 128).unwrap();
        assert_eq!(out, b"7\n", "{source}");
    }
    for (prefix, formal) in [
        ("", "true"),
        ("", "false"),
        ("", "(nil)"),
        ("enum color=red|blue\nuse color::*\n", "red"),
    ] {
        let source = format!("{prefix}{}", fixture.replace("((i))", formal));
        for bad in [source.clone(), source.replace("say: b[3]", "say 1")] {
            assert_eq!(
                error(&bad).cause,
                Cause::Unsupported(yu_syntax::SyntaxKind::IdentifierPattern),
                "{bad}"
            );
        }
    }
    for formal in ["(i,)", "(i as k)", "(i: int)", "()"] {
        let bad = fixture.replace("((i))", formal);
        assert_eq!(
            error(&bad).cause,
            Cause::Unsupported(yu_syntax::SyntaxKind::Pattern),
            "{bad}"
        );
    }
}

#[test]
fn projected_role_arguments_preserve_their_order_through_groups() {
    let src = include_str!("fixtures/grouped-projected-role-arguments.yu");
    for (left, right) in [
        ("l", "r"),
        ("((l))", "r"),
        ("l", "((r))"),
        ("((l))", "((r))"),
    ] {
        let source = src.replace("((l))", left).replace("((r))", right);
        let mut out = Vec::new();
        compile(&source).unwrap().run(&mut out, 128).unwrap();
        assert_eq!(out, b"left|right\nfirst|second\n", "{source}");
    }
    let header = src
        .split("my c=carrier")
        .next()
        .unwrap()
        .replace("l + \"|\" + r", "\"done\"");
    for (left, right) in [("true", "r"), ("l", "nil")] {
        let source = header.replace("((l))", left).replace("((r))", right) + "say 4";
        assert_eq!(error(&source).cause, Cause::RefutableParameter, "{source}");
    }
    for (left, right) in [("((false))", "r"), ("l", "((nil))")] {
        let source = header.replace("((l))", left).replace("((r))", right);
        let issue = error(&source);
        assert_eq!(
            issue.cause,
            Cause::Unsupported(yu_syntax::SyntaxKind::IdentifierPattern),
            "{source}"
        );
    }
    for (left, right) in [
        ("((l,))", "r"),
        ("l", "((r,))"),
        ("()", "r"),
        ("l", "()"),
        ("(l as a)", "r"),
        ("l", "(r:int)"),
    ] {
        let source = header.replace("((l))", left).replace("((r))", right);
        assert_eq!(
            error(&source).cause,
            Cause::Unsupported(yu_syntax::SyntaxKind::Pattern),
            "{source}"
        );
    }
    let duplicate = header.replace("((r))", "((l))");
    assert_eq!(error(&duplicate).cause, Cause::Duplicate("l".into()));
    let wildcard = header.replace("((l))", "((_))").replace("((r))", "((_))")
        + "say: (carrier {mark:3,}).combine \"left\" \"right\"";
    let mut out = Vec::new();
    compile(&wildcard).unwrap().run(&mut out, 128).unwrap();
    assert_eq!(out, b"done\n");

    // An opened nullary constructor is still a test. A name that
    // denotes a unary constructor only when applied can bind a value.
    for prefix in [
        "enum color=red|blue\n",
        "enum color:\n    red int\n    blue\nuse color::*\n",
    ] {
        let source = prefix.to_owned() + &src.replace("((l))", "((red))").replace("l +", "red +");
        let mut out = Vec::new();
        compile(&source).unwrap().run(&mut out, 128).unwrap();
        assert_eq!(out, b"left|right\nfirst|second\n");
    }
    let source =
        "enum color=red|blue\nuse color::*\n".to_owned() + &header.replace("((r))", "((red))");
    assert_eq!(
        error(&source).cause,
        Cause::Unsupported(yu_syntax::SyntaxKind::IdentifierPattern)
    );
}
