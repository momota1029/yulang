//! §4.6, §6.5. Both sides of the callback must fit an established cell.
use super::*;

#[test]
fn sequence_centers_preserve_the_element_and_reference_row() {
    let lib = Prelude::standard().unwrap();
    for ty in [
        "list float",
        "array str",
        "list (int, int)",
        "list (array int)",
    ] {
        let src = format!("pub read (r:ref _ ({ty})) = r.get()");
        let (_, types) = lib.inspect_script(src.into()).unwrap();
        assert_eq!(
            types,
            [("read".into(), Some(format!("ref 'e ({ty}) -> ['e] {ty}")))]
        );
    }
}

#[test]
fn a_reference_holds_the_entire_stored_sequence_fixed() {
    let lib = Prelude::standard().unwrap();
    for (stored, needed, init) in [
        ("list int", "list float", "[1]"),
        ("array int", "list int", "[1]"),
        ("list int", "array int", "[1]"),
        ("list (array int)", "list (list int)", "[[1]]"),
        ("list (list int)", "list (array int)", "[[1]]"),
        ("list (int,int)", "list (int,int,int)", "[(1,2)]"),
    ] {
        for call in ["read &xs", "my cold()=read &xs\n7"] {
            let src =
                format!("my read (r:ref _ ({needed}))=r.get()\nmy $xs:{stored}={init}\n{call}");
            let error = lib.compile_script(src.clone().into()).err().unwrap();
            if needed == "list (int,int,int)" {
                // A call may report the tuple width directly. In an
                // uncalled function this is a failed interval check.
                assert!(
                    matches!(error.cause, Cause::Arity | Cause::InconsistentTypes),
                    "{src}: {error:?}"
                );
            } else {
                assert_eq!(error.cause, Cause::InconsistentTypes, "{src}");
            }
        }
    }
}

#[test]
fn aliases_and_conditional_references_keep_every_write_constraint() {
    let lib = Prelude::standard().unwrap();
    for source in [
        "my push (r:ref _ (list int))=r.update (\\v -> v+[1])\nmy $xs=[2]\npush &xs\nmy v:array int = $xs\nv",
        "my read (r:ref _ (list float))=r.get()\nmy $xs:list float=[1.0]\nmy $ys:array float=[2.0]\nread (if true: &xs else: &ys)",
        "type pairs=list (int,int)\nmy bad(r:ref _ pairs)=r.update (\\_ -> [(1,false)])\n7",
        "my $xs:list int=[1]\nmy a:ref _ _ = &xs\na.update (\\_ -> [true])",
        r#"my read(r:ref _ (list float))=r.get()
my bad=ref {run: \f -> {f ["bad"]; ()}}
read bad"#,
    ] {
        let error = lib.compile_script(source.into()).err().unwrap();
        assert_eq!(error.cause, Cause::InconsistentTypes, "{source}");
    }
}

#[test]
fn a_forwarded_item_write_checks_the_payload_against_the_actual_cell() {
    let lib = Prelude::standard().unwrap();
    let writers = "struct R 'a {n:'a}
my put &a x = &a[0] = R {n:x}
my forward &b x = put &b x";
    let init = "my $w:list (R int)=[R {n:2}]";
    let src = format!("{writers}\n{init}\nmy old = $w\nforward &w 9\n(old[0].n,$w[0].n)");
    let script = lib.compile_script(src.into()).unwrap();
    assert_eq!(script.run(&mut Vec::new(), 64).unwrap(), ["()", "(2, 9)"]);

    for source in [
        format!("{writers}\n{init}\nforward &w false\n$w[0].n"),
        format!("{writers}\nmy cold() =\n    {init}\n    forward &w false\n7"),
        format!("struct R 'a {{n:'a}}\nmy set &a = &a[0] = R {{n:true}}\n{init}\nset &w\n7"),
        "struct R 'a {n:'a}
my set &a = &a = [[R {n:9}]]
my $xs:list (list (R bool))=[[R {n:true}]]
set &xs
7"
        .into(),
    ] {
        for err in [
            lib.inspect_script(source.clone().into())
                .err()
                .expect(&source),
            lib.compile_script(source.clone().into())
                .err()
                .expect(&source),
        ] {
            assert_eq!(err.cause, Cause::InconsistentTypes, "{source}");
        }
    }
}

#[test]
fn a_constructed_item_is_a_write_and_does_not_restrict_a_top_center() {
    let lib = Prelude::standard().unwrap();
    for (rhs, expected) in [
        ("&a[0] = C {n:2}", "[C { n: 2 }]"),
        ("&a = [[R {n:9}]]", "[[R { n: 9 }]]"),
    ] {
        let src = format!(
            "struct C {{n:int}}
struct R 'a {{n:'a}}
my put &a = {rhs}
my $xs:list any=[false]
put &xs
$xs"
        );
        let script = lib
            .compile_script(src.clone().into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"));
        assert_eq!(script.run(&mut Vec::new(), 64).unwrap(), ["()", expected]);
    }
}

#[test]
fn a_reference_reader_preserves_both_head_choices_until_the_caller() {
    let lib = Prelude::standard().unwrap();
    for (body, expected) in [
        ("my size &a = builtin::length $a\nsize &xs", &["2"][..]),
        (
            "my extend &a = &a = [.. $a, 3]\nmy g &b = extend &b\ng &xs\n$xs",
            &["()", "[1, 2, 3]"],
        ),
        ("my erase &a = &a = []\nerase &xs\n$xs", &["()", "[]"]),
        ("my copy &a = $a + [3]\ncopy &xs", &["[1, 2, 3]"]),
    ] {
        for head in ["array", "list"] {
            let src = format!("my $xs:{head} int=[1,2]\n{body}");
            let script = lib
                .compile_script(src.clone().into())
                .unwrap_or_else(|e| panic!("{src}: {e:?}"));
            assert_eq!(script.run(&mut Vec::new(), 64).unwrap(), expected, "{src}");
        }
    }

    for src in [
        "my extend &a = &a = $a+[3]\nmy $xs:array int=[1]\nextend &xs",
        "my copy &a = $a+[3]\nmy $xs:array int=[1]\nmy y:array int=copy &xs\ny",
        "my choose &a = if true: $a else: []\nmy $xs:list int=[1]\nmy y:array int=choose &xs\ny",
    ] {
        let err = lib.compile_script(src.into()).err().expect(src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn a_sequence_center_uses_its_lexical_declaration() {
    #[derive(serde::Deserialize)]
    struct Case {
        name: String,
        source: String,
        span: Option<String>,
        error: Option<String>,
        stdout: Option<String>,
        types: Option<Vec<(String, Option<String>)>>,
        status: Option<String>,
    }

    let lib = Prelude::standard().unwrap();
    let cases: Vec<Case> =
        serde_json::from_str(include_str!("../fixtures/reference-sequence-heads.json")).unwrap();
    for case in cases {
        let checked = lib.inspect_script(case.source.clone().into());
        if let Some(span) = case.span {
            let pos = case.source.rfind(&span).expect(&case.name);
            let error = checked.err().expect(&case.name);
            assert_eq!(
                format!("{:?}", error.cause),
                case.error.unwrap(),
                "{}",
                case.name
            );
            assert_eq!(error.range, pos..pos + span.len(), "{}", case.name);
            assert_eq!(
                lib.compile_script(case.source.into()).err().as_ref(),
                Some(&error),
                "{}",
                case.name
            );
        } else {
            let (script, types) = checked.unwrap_or_else(|e| panic!("{}: {e:?}", case.name));
            let expected = case.types.unwrap();
            assert_eq!(types, expected, "{}", case.name);
            assert_eq!(
                types.iter().any(|(_, t)| t.is_none()),
                case.status.as_deref() == Some("deferred"),
                "{}",
                case.name
            );
            let mut out = Vec::new();
            script.run(&mut out, 65536).expect(&case.name);
            assert_eq!(out, case.stdout.unwrap().as_bytes(), "{}", case.name);
        }
    }
}
