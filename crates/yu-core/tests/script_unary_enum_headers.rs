#![cfg(feature = "syntax")]
//! §§4.2, 4.5, 4.7. A written unary enum header connects its
//! declaration's value parameter to the surrounding rigid binder.
use yu_core::effect::nominal::syntax::{Prelude, script::cps::Error};

#[test]
fn unary_enum_parameters_and_results_share_the_header_binder() {
    let lib = Prelude::standard().unwrap();
    for (name, param) in [
        ("box", "'a"),
        ("list", "'a"),
        ("array", "'a"),
        ("box", "(('a))"),
    ] {
        let src = format!(
            "enum {name} 'a=one 'a\nour extract(x:{name} {param}):'a=case x: {name}::one v -> v\nour make(x:'a):{name} {param}={name}::one x\nsay:extract(make(7))\nsay:extract(make(true))"
        );
        let (script, machine) = lib
            .compile_cps_at(src.clone().into(), None)
            .unwrap_or_else(|err| panic!("{src}: {err:?}"));
        let mut out = Vec::new();
        script.run(&mut out, 65536).unwrap();
        assert_eq!(out, b"7\ntrue\n", "{src}");
        assert_eq!(machine.run(65536).unwrap(), out, "{src}");
        let (_, types) = lib.inspect_script(src.clone().into()).unwrap();
        assert_eq!(
            types,
            vec![
                ("extract".to_owned(), Some(format!("{name} 'a -> 'a"))),
                ("make".to_owned(), Some(format!("'a -> {name} 'a"))),
            ],
            "{src}"
        );
    }
}

#[test]
fn an_open_unary_enum_does_not_weaken_its_rigid_or_nominal_constraints() {
    let lib = Prelude::standard().unwrap();
    let header = "enum box 'a=one 'a\nenum other 'a=one 'a\n";
    for body in [
        "our bad(x:box (('a))):box ('a)=box::one true",
        "our bad(x:box ('a)):box ('a)=other::one x",
        "our bad(x:box ('a,)):'a=case x: box::one v -> v\nsay:bad(box::one true)",
        "our bad(x:box 'a):'a=7\nsay:bad(box::one true)",
        "our bad(x:'a):box 'a=box::one 7\nsay:bad(true)",
        "our bad(x:box 'a,y:'a):'a=7\nsay:bad(box::one true,false)",
        "our bad(x:box 'a,y:'b):'a=y\nsay:bad(box::one 7,false)",
        "our bad(x:'a):box 'b=box::one x\nsay:bad(7)",
        "our pick(x:box 'a,y:'a):'a=if true: y else: (case x: box::one v -> v)\nmy q:int=pick(box::one 7,false)\nsay q",
        "my take(x:box 'a)=7\nsay:take(other::one 7)",
        "my value:box 'a=box::one 7\nsay 1",
    ] {
        let src = format!("{header}{body}");
        let error = lib.inspect_script(src.clone().into()).err().expect(&src);
        assert_eq!(
            lib.compile_script(src.clone().into()).err().as_ref(),
            Some(&error),
            "{src}"
        );
        let Err(Error::Script(direct)) = lib.compile_cps_program_at(src.clone().into(), None)
        else {
            panic!("the CPS checker accepted a nonconforming header: {src}");
        };
        assert_eq!(direct.cause, error.cause, "{src}");
        assert_eq!(direct.range, error.range, "{src}");
    }
}

#[test]
fn a_result_only_enum_annotation_connects_to_a_checked_input_binder() {
    let lib = Prelude::standard().unwrap();
    let src =
        "enum box 'a=one 'a\nour make(x:'a):box 'a=box::one x\nsay:case make(7): box::one v -> v";
    let (script, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(
        types,
        [("make".to_owned(), Some("'a -> box 'a".to_owned()))]
    );
    let mut output = Vec::new();
    script.run(&mut output, 65536).unwrap();
    assert_eq!(output, b"7\n");
    let direct = lib.compile_cps_program_at(src.into(), None).unwrap();
    assert_eq!(direct.run(65536).unwrap(), output);
}
