#![cfg(feature = "syntax")]
//! §2.4. Importing a module must preserve its declaration identities.
use yu_core::effect::nominal::syntax::Prelude;

#[test]
fn explicit_prelude_reuses_implicit_declarations() {
    let lib = Prelude::standard().unwrap();
    for body in [
        "our id x = x\nid 7",
        "mod m:\n    pub id x = x\nour apply f x = f x\napply m::id 7",
        "{ my $sum = 1; for i in 1..3: &sum = $sum + i; $sum }",
    ] {
        let src = format!("use std::prelude::*\nuse std::prelude::*\n{body}");
        let (script, types) = lib.inspect_script(src.into()).unwrap();
        assert_eq!(types, lib.inspect_script(body.into()).unwrap().1);
        assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["7"]);
    }
    assert!(lib.compile_script("use std::prelud::*\n1".into()).is_err());
}

#[test]
fn a_qualified_send_and_a_short_catch_use_one_nominal_operation() {
    let lib = Prelude::standard().unwrap();
    for (send, arm) in [
        ("std::io::console::out::write", "out::write"),
        ("out::write", "std::io::console::out::write"),
        ("std::io::console::print", "std::io::console::out::write"),
    ] {
        let src = format!(
            r#"our emit s = {send} s
catch emit "hi": {arm} text, k -> print ("caught " + text)"#
        );
        let (script, types) = lib.inspect_script(src.into()).unwrap();
        assert_eq!(types, [("emit".into(), Some("str -> [out] ()".into()))]);
        let mut out = Vec::new();
        script.run(&mut out, 64).unwrap();
        assert_eq!(out, b"caught hi");
    }
}

#[test]
fn qualified_names_keep_their_declaration_across_local_shadows() {
    let src = r#"act out:
    our write: int -> int
my print s = s
our emit s = std::io::console::out::write s
catch emit "x": std::io::console::out::write text, k -> std::io::console::print ("got " + text)
catch out::write 9: out::write n,k -> k (n+1)"#;
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [(
            "emit".into(),
            Some("str -> [std::io::console::out] ()".into())
        )]
    );
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 64).unwrap(), ["()", "10"]);
    assert_eq!(out, b"got x");
}

#[test]
fn qualified_handlers_and_functions_share_the_open_interface() {
    let lib = Prelude::standard().unwrap();
    let short = "our xs x = nondet::list (each x)\nxs [1,2]";
    let long =
        "our xs x = std::control::nondet::nondet::list (std::control::nondet::each x)\nxs [1,2]";
    let (script, types) = lib.inspect_script(long.into()).unwrap();
    assert_eq!(types, lib.inspect_script(short.into()).unwrap().1);
    assert!(types[0].1.is_some());
    assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["[1, 2]"]);
}

#[test]
fn value_imports_use_exported_names_in_their_lexical_scope() {
    use yu_core::effect::nominal::syntax::Cause;
    let lib = Prelude::standard().unwrap();
    for src in [
        "use std::text::str::*\nuse std::text::str::*\nlen (trim \" ab \")",
        "use std::text::str::{trim as strip,len}\nlen (strip \" ab \")",
        "mod m:\n    use std::text::str::*\n    pub t x = trim x\n(m::t \" ab \").len",
        "use std::text::str::*\nmy trim x = 2\ntrim 8",
        "mod other:\n    pub trim x = x\nuse std::text::str::*\nuse other::*\nlen \"ab\"",
    ] {
        let script = lib
            .compile_script(src.into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"));
        assert_eq!(script.run(&mut Vec::new(), 64).unwrap(), ["2"], "{src}");
    }
    for (src, cause) in [
        (
            "use std::text::str::* without trim\ntrim \" a \"",
            Cause::Unknown("trim".into()),
        ),
        (
            "mod m:\n    use std::text::str::*\n    pub t x=trim x\ntrim \" a \"",
            Cause::Unknown("trim".into()),
        ),
        (
            "use std::text::str::trim\nmy trim x=x\ntrim 1",
            Cause::Duplicate("trim".into()),
        ),
        (
            "mod other:\n    pub trim x = x\nuse std::text::str::*\nuse other::*\ntrim 1",
            Cause::Ambiguous("trim".into()),
        ),
    ] {
        assert_eq!(
            lib.compile_script(src.into()).err().unwrap().cause,
            cause,
            "{src}"
        );
    }
}

#[test]
fn an_imported_output_function_retains_its_effect() {
    let src = "use std::io::console::print as put\nour emit x = put x\nemit \"hi\"";
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types, [("emit".into(), Some("str -> [out] ()".into()))]);
    let mut out = Vec::new();
    script.run(&mut out, 64).unwrap();
    assert_eq!(out, b"hi");
}

#[test]
fn linked_writes_across_a_resumption_still_observe_catches_and_io_errors() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let source = r#"mod printer:
    pub line s = say s
act ping:
    our ask: () -> str
my body () = {printer::line "before"; my text = ping::ask(); printer::line text; printer::line "after"}
catch body(): ping::ask (), k -> {printer::line "during"; k "reply"; printer::line "returned"}
catch printer::line "inside": out::write text, k -> {print ("caught " + text); k ()}
printer::line "end""#;
    let script = Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .unwrap();
    let mut out = Vec::new();
    script.run(&mut out, 128).unwrap();
    assert_eq!(
        out,
        b"before\nduring\nreply\nafter\nreturned\ncaught inside\nend\n"
    );
    let mut limited = [0; 9];
    assert!(matches!(
        script.run(&mut limited.as_mut_slice(), 128),
        Err(RunError::Io(e)) if e.kind() == std::io::ErrorKind::WriteZero
    ));
    assert_eq!(&limited, b"before\ndu");
}
