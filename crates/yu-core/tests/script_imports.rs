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
