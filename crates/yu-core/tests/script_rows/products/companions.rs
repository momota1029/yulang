//! §§4.3, 6.4. The first use must not fix a generic reader's receiver.
use super::*;

#[test]
fn a_standard_receiver_specializes_each_reopened_read() {
    for (member, parameter, output) in [
        ("starts_with \"d\"", "str", "bool"),
        ("trim.len", "str", "int"),
        ("find \"o\"", "str", "opt range"),
        ("first", "list int", "opt int"),
    ] {
        let code = format!("my g x=x.{member}\nmy h x=g x\npub use_it(x:{parameter})=h x");
        check(&code, &[("use_it", &format!("{parameter} -> {output}"))]);
    }
    let code =
        "my g x=x.starts_with \"d\"\nsay: g ({say 1; \"dog\"})\nsay: [\"dog\",\"cat\"].map g";
    let mut out = Vec::new();
    compile(code).run(&mut out, 512).unwrap();
    assert_eq!(out, b"1\ntrue\n[true, false]\n");
}

#[test]
fn the_same_reader_can_project_a_nominal_or_an_anonymous_field() {
    let code = r#"struct S {starts_with: str -> int}
my g x=x.starts_with "d"
my a = {starts_with:\s -> 7, extra:false}
my b = S {starts_with:\s -> 9}
(g "dog",g a,g b,g "cat")
(g a,g "dot",g b,g a)"#;
    assert_eq!(
        compile(code).run(&mut Vec::new(), 512).unwrap(),
        ["(true, 7, 9, false)", "(7, true, 9, 7)"]
    );
}

#[test]
fn a_delayed_get_keeps_reference_access_local_to_its_receiver() {
    let code = r#"my read r=r.get()
my inc r=r.update (\x -> x+2)
my $n:int=3
my $xs:list int=[1,2]
my a={get:\() -> "ok",extra:false}
my before = read &n
inc &n
(before,read &xs,read a,read &n)"#;
    let result = compile(code).run(&mut Vec::new(), 512).unwrap();
    assert_eq!(result.last().unwrap(), r#"(3, [1, 2], "ok", 5)"#);
}

#[test]
fn method_demands_keep_input_output_and_effect_checks() {
    let lib = Prelude::standard().unwrap();
    for code in [
        "my g (x:{len:int})=x.len\ng \"dog\"",
        "my g x=x.starts_with 1\nmy bad()=g \"dog\"\n7",
        "my g x=x.len\nmy n:bool=g \"dog\"",
        "my g x=x.len\nmy p()=g false\n7",
        "my g x=x.first\nmy n:opt str=g [1]",
        "my g x=x.get()\nmy $n:int=1\nmy bad:bool=g &n",
        "my g x=x.update (\\_ -> false)\nmy $n:int=3\nmy bad()=g &n\n7",
    ] {
        let error = lib
            .compile_script(code.into())
            .err()
            .unwrap_or_else(|| panic!("{code}"));
        assert_eq!(error.cause, Cause::InconsistentTypes, "{code}");
    }
    let code = r#"act q:
    our get: () -> int
my g x=x.starts_with "d"
my a = {starts_with:\s -> q::get(), extra:true}
g a"#;
    let error = lib.compile_script(code.into()).err().unwrap();
    assert!(matches!(error.cause, Cause::Unhandled(_)));
}
