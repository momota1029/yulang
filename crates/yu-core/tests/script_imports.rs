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
