//! §6.3. Named requirements survive generalization, including unused ones.
use super::*;

const ROLE: &str = "role Read 'a 'k:
    type item
    our a.read: 'k -> item
struct leaf { value:int }
";
const IMPL: &str = "impl leaf: Read int:
    type item=int
    our x.read i = x.value+i
";
const HELPER: &str = "our helper(doc:'doc): int =
    where 'doc: Read int
    doc.read 1
";

fn reject(src: String) -> Cause {
    let p = Prelude::standard().unwrap();
    let e = p.compile_script(src.clone().into()).err().expect(&src);
    assert!(p.inspect_script(src.into()).is_err());
    e.cause
}

#[test]
fn one_slot_for_the_written_requirement_and_the_method() {
    let s = format!("{ROLE}{HELPER}");
    let ty = [("helper", "'a -> int where 'a: Read(int, item = ('b & int))")];
    check(&s, &ty);
    let s = format!("{s}{IMPL}helper (leaf {{value:10}})");
    for form in [
        "'doc: Read int",
        "Read('doc, int)",
        "Read 'doc int",
        "'doc: Read int, Read('doc,int)",
    ] {
        let src = s.replace("'doc: Read int", form);
        check(&src, &ty);
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["11"]);
    }
}

#[test]
fn an_unused_requirement_still_selects_a_dictionary_and_checks_its_bound() {
    let helper = HELPER
        .replace("doc.read 1", "2")
        .replace("Read int", "Read(int,item=float)");
    let s = format!("{ROLE}{helper}{IMPL}helper (leaf {{value:10}})");
    check(
        &s,
        &[(
            "helper",
            "'a -> int where 'a: Read(int, item = ('b & float))",
        )],
    );
    assert_eq!(compile(&s).run(&mut Vec::new(), 128).unwrap(), ["2"]);
    assert_eq!(
        reject(s.replace("item=float", "item=bool")),
        Cause::InconsistentTypes
    );
    for value in ["(leaf {value:10})", "[1]", "\"str\""] {
        assert_eq!(
            reject(format!("{ROLE}{helper}helper {value}")),
            Cause::Unknown("Read".into())
        );
    }
    assert_eq!(
        reject(format!(
            "{ROLE}{}",
            helper.replace("where 'doc", "where 'unbound")
        )),
        Cause::Unknown("'unbound".into())
    );
}

#[test]
fn key_parameters_and_nullary_nominal_keys() {
    let source = format!(
        "{ROLE}our helper(doc:'doc,k:'k) =
    where Read('doc,'k)
    doc.read k
{IMPL}helper (leaf {{value:10}}) 1"
    );
    check(
        &source,
        &[("helper", "'a -> 'b -> 'c where 'a: Read('b, item = 'c)")],
    );
    assert_eq!(compile(&source).run(&mut Vec::new(), 128).unwrap(), ["11"]);
    let source = format!(
        "{ROLE}struct key {{n:int}}
our helper(doc:'doc): int =
    where 'doc: Read key
    doc.read (key {{n:1}})
impl leaf: Read key:
    type item=int
    our x.read i = x.value
helper (leaf {{value:10}})"
    );
    check(
        &source,
        &[("helper", "'a -> int where 'a: Read(key, item = ('b & int))")],
    );
    assert_eq!(compile(&source).run(&mut Vec::new(), 128).unwrap(), ["10"]);
}

#[test]
fn an_impl_can_call_a_qualified_helper_on_both_children() {
    let source = format!(
        "{ROLE}struct pair 'h 't {{ head:'h, tail:'t }}
{HELPER}{IMPL}impl (pair 'h 't): Read int:
    where 'h: Read int
    where 't: Read int
    type item=int
    our x.read i =
        my left = helper x.head
        my right = helper x.tail
        left + right
my a=leaf {{value:10}}
my b=pair {{head:a,tail:a}}
b.read 1"
    );
    assert_eq!(compile(&source).run(&mut Vec::new(), 128).unwrap(), ["22"]);
}

#[test]
fn a_local_function_and_its_alias_open_only_at_the_call() {
    let s = format!(
        "{ROLE}our outer x =
    my local(t:'a) =
        where 'a: Read int
        1
    my alias=local
    alias x
{IMPL}outer (leaf {{value:10}})"
    );
    check(&s, &[("outer", "'a -> int where 'a: Read(int, item = 'b)")]);
    assert_eq!(compile(&s).run(&mut Vec::new(), 128).unwrap(), ["1"]);
    assert_eq!(reject(s.replace(IMPL, "")), Cause::Unknown("Read".into()));
}

#[test]
fn standard_operator_requirements_share_the_inferred_carrier() {
    let source = "our twice(x: 'a) =
    where 'a: Add
    x.add x
";
    for form in ["'a: Add", "Add 'a", "Add('a)"] {
        let s = source.replace("'a: Add", form);
        check(&s, &[("twice", "'a -> 'a where 'a: Add")]);
        let calls = format!("{s}twice 3\ntwice \"hi\"");
        assert_eq!(
            compile(&calls).run(&mut Vec::new(), 128).unwrap(),
            ["6", "\"hihi\""]
        );
    }
    let unused = source.replace("x.add x", "1");
    check(&unused, &[("twice", "'a -> int where 'a: Add")]);
    assert_eq!(
        reject(format!("{unused}twice true")),
        Cause::InconsistentTypes
    );
}

#[test]
fn written_formatting_roles_share_inferred_requirements() {
    let quote = r#"pub quote(x: 'a) =
    where 'a: Display
    "「" + x.show + "」"
say: quote 42"#;
    check(quote, &[("quote", "'a -> str where 'a: Display")]);
    let mut out = Vec::new();
    compile(quote).run(&mut out, 128).unwrap();
    assert_eq!(out, "「42」\n".as_bytes());
    let both = "pub both(x: 'a) =
    where Display 'a, Debug('a)
    (x.show, x.debug)";
    check(
        both,
        &[("both", "'a -> (str, str) where 'a: Display, 'a: Debug")],
    );
}

#[test]
fn unused_formatting_requirements_still_check_the_receiver() {
    // Inferred sites retain the specific diagnostic from the emitter.
    let hidden = "struct hidden {v:int}\nmy x = hidden {v:1,}\n";
    for expr in ["say x", "x.show", r#""%{x}""#] {
        let error = Prelude::standard()
            .unwrap()
            .compile_script(format!("{hidden}{expr}").into())
            .err()
            .unwrap();
        assert!(matches!(error.cause, Cause::Unsupported(_)), "{error:?}");
    }
    for role in ["Display", "Debug"] {
        let unused = format!("pub ignore(x: 'a) =\n    where 'a: {role}\n    0\n");
        check(
            &unused,
            &[("ignore", &format!("'a -> int where 'a: {role}"))],
        );
        for arg in ["(\\x -> x)", "(hidden {v:1,})"] {
            let src = format!("struct hidden {{v:int}}\n{unused}ignore {arg}");
            assert_eq!(reject(src), Cause::InconsistentTypes);
        }
        assert_eq!(
            reject(unused.replace("where 'a", "where 'other")),
            Cause::Unknown("'other".into())
        );
    }
}

#[test]
fn a_nominal_display_extends_the_standard_role_but_a_local_role_shadows_it() {
    let source = r#"struct counter {n:int} with:
    impl Display:
        pub c.show = "count=%{c.n}"
pub render(x:'a) =
    where 'a: Display
    x.show
render 42
render: counter {n:7,}"#;
    check(source, &[("render", "'a -> str where 'a: Display")]);
    assert_eq!(
        compile(source).run(&mut Vec::new(), 128).unwrap(),
        [r#""42""#, r#""count=7""#]
    );

    let local = r#"role Display 'a:
    our a.pretty: str
impl Display int:
    our x.pretty = "mine"
pub render(x:'a) =
    where 'a: Display
    x.pretty
render 42"#;
    check(local, &[("render", "'a -> str where 'a: Display")]);
    assert_eq!(
        compile(local).run(&mut Vec::new(), 128).unwrap(),
        [r#""mine""#]
    );
}

#[test]
fn nominal_associated_bounds_and_unrepresented_result_arguments() {
    let src = "struct cmd 'k 'v {format:'k}
role Read 'a 'k:
    type item
    our a.read: cmd 'k item -> item
struct node {v:int}
struct other {v:int}
struct key {n:int}
struct leaf {value:int}
our request (): cmd key node = cmd {format:key {n:1}}
our helper(doc:'doc): node =
    where 'doc: Read key
    doc.read (request())
impl leaf: Read key:
    type item=node
    our x.read _ = node {v:x.value}
helper (leaf {value:10})";
    let types = [
        ("request", "() -> cmd(key, node)"),
        ("helper", "'a -> node where 'a: Read(key, item = node)"),
    ];
    let written = src.replace("Read key\n", "Read(key, item=node)\n");
    for s in [
        src.to_owned(),
        written.clone(),
        written.replace("): node =", ") ="),
    ] {
        check(&s, &types);
        assert_eq!(
            compile(&s).run(&mut Vec::new(), 128).unwrap(),
            ["node { v: 10 }"]
        );
    }
    for bad in [
        src.replace("cmd key node", "cmd key other"),
        src.replace("item=node", "item=other")
            .replace("= node {v:", "= other {v:"),
        src.replace("format:key", "format:other")
            .replace("{n:1}", "{v:1}"),
    ] {
        assert_eq!(reject(bad), Cause::InconsistentTypes);
    }
}

#[test]
fn closed_structure_converts_repeated_fields_in_parameter_order() {
    let src = "struct pair 'a 'b {z:'b, x:'a, y:'a}
our p (): pair float str = pair {z:\"ho\",x:1,y:2}
p()";
    check(src, &[("p", "() -> pair(float, str)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["pair { z: \"ho\", x: 1.0, y: 2.0 }"]
    );
    assert_eq!(
        reject(src.replace("y:2", "y:true")),
        Cause::InconsistentTypes
    );
}

#[test]
fn opening_standard_roles_preserves_identity_and_checks_explicit_names() {
    let quote = "pub quote(x: 'a) =\n    where 'a: Display\n    x.show\nquote 42";
    for names in ["Display", "*", "{Display, Debug}", "{*, Display}"] {
        let src = format!("use std::core::fmt::{names}\n{quote}");
        check(&src, &[("quote", "'a -> str where 'a: Display")]);
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            [r#""42""#]
        );
    }
    for path in ["num::Add", "core::cmp::Eq", "data::fold::Fold"] {
        let src = format!(
            "use std::{path}\npub double(x: 'a) =\n    where 'a: Add\n    x + x\ndouble 21"
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["42"]);
    }
    let local = "role Display 'a:\n    our a.pretty: str\n";
    check(&format!("use std::core::fmt::*\n{local}"), &[]);
    assert_eq!(
        reject(format!("use std::core::fmt::Display\n{local}")),
        Cause::Duplicate("Display".into())
    );
    assert_eq!(
        reject("use std::core::fmt::Missing".into()),
        Cause::Unknown("Missing".into())
    );
}
