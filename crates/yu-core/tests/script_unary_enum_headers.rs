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

#[test]
fn a_scalar_enum_argument_does_not_make_the_other_binder_nonrigid() {
    let lib = Prelude::standard().unwrap();
    for (decl, ty, first, second) in [
        ("enum box 'a=one 'a", "box int", "box::one 1", "box::one 2"),
        (
            "enum box 'a=one 'a",
            "box (int)",
            "box::one 1",
            "box::one 2",
        ),
        (
            "enum list 'a=one 'a",
            "list int",
            "list::one 1",
            "list::one 2",
        ),
        (
            "enum duo 'a 'b=lhs 'a | rhs 'b",
            "duo int bool",
            "duo::lhs 1",
            "duo::rhs true",
        ),
    ] {
        for call in [String::new(), format!("\nsay:bad({first},false)")] {
            let src = format!("{decl}\nour bad(x:{ty},y:'a):'a=7{call}");
            let err = lib.inspect_script(src.clone().into()).err().expect(&src);
            assert_eq!(
                err.cause,
                yu_core::effect::nominal::syntax::Cause::InconsistentTypes
            );
            assert_eq!(&src[err.range.clone()], "7", "{src}");
            assert_eq!(
                lib.compile_script(src.clone().into()).err().as_ref(),
                Some(&err),
                "{src}"
            );
            let Err(Error::Script(direct)) = lib.compile_cps_program_at(src.clone().into(), None)
            else {
                panic!("the CPS checker accepted a nonconforming header: {src}");
            };
            assert_eq!(direct.cause, err.cause, "{src}");
            assert_eq!(direct.range, err.range, "{src}");
        }
        let src = format!(
            "{decl}\nour keep(x:{ty},y:'a):'a=y\nsay:keep({first},7)\nsay:keep({second},false)"
        );
        let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
        assert_eq!(
            types,
            [(
                "keep".to_owned(),
                Some(format!("{} -> 'a -> 'a", ty.replace(['(', ')'], "")))
            )],
            "{src}"
        );
        let mut output = Vec::new();
        script.run(&mut output, 65536).unwrap();
        assert_eq!(output, b"7\nfalse\n", "{src}");
        let direct = lib
            .compile_cps_program_at(src.clone().into(), None)
            .unwrap();
        assert_eq!(direct.run(65536).unwrap(), output, "{src}");
    }
}

#[test]
fn whole_type_groups_preserve_the_checked_unary_enum_header() {
    let lib = Prelude::standard().unwrap();
    for (input, result) in [
        ("(box 'a)", "box 'a"),
        ("box 'a", "((box 'a))"),
        ("((box 'a))", "(box 'a)"),
        ("(box (('a)))", "((box ('a)))"),
    ] {
        let src = format!(
            "enum box 'a=one 'a\nour keep(x:{input}):{result}=x\nsay:keep(box::one 7)\nsay:keep(box::one false)"
        );
        let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
        assert_eq!(
            types,
            [("keep".to_owned(), Some("box 'a -> box 'a".to_owned()))],
            "{src}"
        );
        let mut out = Vec::new();
        script.run(&mut out, 65536).unwrap();
        assert_eq!(out, b"one 7\none false\n", "{src}");
        let direct = lib
            .compile_cps_program_at(src.clone().into(), None)
            .unwrap();
        assert_eq!(direct.run(65536).unwrap(), out, "{src}");
    }
    // Resolve the enum at the written header, not at its caller.
    let src = "mod inner:\n    pub enum box 'a=one 'a\n    pub take(x:((box 'a))):'a=case x: box::one v -> v\nsay:inner::take(inner::box::one 3)";
    let (script, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(
        types,
        [("inner::take".to_owned(), Some("box 'a -> 'a".to_owned()))]
    );
    let mut out = Vec::new();
    script.run(&mut out, 65536).unwrap();
    assert_eq!(out, b"3\n");
    // Module declarations are outside the experimental CPS subset,
    // regardless of whether the enum header is grouped.
    for src in [src.to_owned(), src.replace("((box 'a))", "box 'a")] {
        let Err(Error::OutsideSubset(issue)) = lib.compile_cps_program_at(src.into(), None) else {
            panic!("the unchanged CPS module boundary was not reported");
        };
        assert_eq!(
            issue.cause,
            yu_core::effect::nominal::syntax::Cause::Unsupported(
                yu_syntax::SyntaxKind::ModDeclaration
            )
        );
    }
}

#[test]
fn whole_type_groups_do_not_create_a_new_header_or_waive_rigidity() {
    let lib = Prelude::standard().unwrap();
    let decl = "enum box 'a=one 'a\nenum other 'a=one 'a\n";
    for body in [
        "our bad(x:(box 'a)):(box 'a)=box::one true",
        "our bad(x:(box 'a)):(box 'a)=box::one true\nsay:bad(box::one 7)",
        "our take(x:(box 'a)):'a=case x: box::one v -> v\nsay:take(other::one 7)",
        "our take(x:(box 'a,))=7\nsay:take(box::one 7)",
        "my v:(box 'a)=box::one 7\nsay:v",
        // The local alias must not be interpreted as the outer enum.
        "mod inner:\n    pub type box 'a=list 'a\n    pub take(x:(box 'a))=7\nsay:inner::take(box::one 7)",
    ] {
        let src = format!("{decl}{body}");
        let err = lib.inspect_script(src.clone().into()).err().expect(&src);
        assert_eq!(
            lib.compile_script(src.clone().into()).err().as_ref(),
            Some(&err),
            "{src}"
        );
        let Err(Error::Script(direct)) = lib.compile_cps_program_at(src.clone().into(), None)
        else {
            panic!("the CPS checker accepted a nonconforming header: {src}");
        };
        assert_eq!(direct.cause, err.cause, "{src}");
        assert_eq!(direct.range, err.range, "{src}");
    }
}
