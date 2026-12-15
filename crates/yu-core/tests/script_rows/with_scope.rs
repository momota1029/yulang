//! §3.5. A target and the declarations below it have different scopes.
use super::*;

fn rejected(src: &str) -> Cause {
    Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .err()
        .expect("invalid with group")
        .cause
}

#[test]
fn full_chain_sees_forward_values_and_each_use_opens_the_lambda() {
    let src = r#"our area r = c * r with:
    our c = base * 2
    our base = 3
    our d = f "ok"
    our f = \x -> x
    my unused = f 1
area 2"#;
    assert_eq!(compile(src).run(&mut Vec::new(), 20).unwrap(), ["12"]);
    let src = r#"our pair x = (id x, id "ok") with:
    pub id = \z -> z
pair 2"#;
    check(src, &[("pair", "'a -> ('a, str)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 20).unwrap(),
        ["(2, \"ok\")"]
    );
}

#[test]
fn private_shadow_only_affects_initializers_and_their_closures() {
    let src = "our f x = add x with:
    my x = 7
    pub add y = x + y
f 10
f 2";
    assert_eq!(compile(src).run(&mut Vec::new(), 20).unwrap(), ["17", "9"]);
    assert!(
        matches!(rejected("our f x = secret with:\n    my secret = 7"),Cause::Unknown(name) if name=="secret")
    );
    assert!(
        matches!(rejected("our f x = n with:\n    pub n = x\nn"),Cause::Unknown(name) if name=="n")
    );
    let src = "our f x = y with:\n    our y = x with:\n        our x = 5\nf 2";
    check(src, &[("f", "any -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 20).unwrap(), ["5"]);
}

#[test]
fn transitive_initialization_checks_include_private_helpers() {
    let src = "our f x = n with:
    our n = helper x
    my helper i = later + i
    my later = x + 1";
    assert!(matches!(rejected(src), Cause::BeforeInitialization(_)));
    let src = src.replace("x + 1", "off");
    assert_eq!(
        compile(&format!("{src}\nmy off = 5\nf 7"))
            .run(&mut Vec::new(), 20)
            .unwrap(),
        ["12"]
    );
    assert!(matches!(
        rejected("our f x = x with:\n    my n: str = 1"),
        Cause::InconsistentTypes
    ));
}

#[test]
fn unused_initializers_contribute_effects_in_source_order() {
    let src = "our f x = x with:
    my first = say \"first\"
    our second = say \"second\"
f 2";
    check(src, &[("f", "'a -> [out] 'a")]);
    let mut output = Vec::new();
    assert_eq!(compile(src).run(&mut output, 20).unwrap(), ["2"]);
    assert_eq!(output, b"first\nsecond\n");
}
