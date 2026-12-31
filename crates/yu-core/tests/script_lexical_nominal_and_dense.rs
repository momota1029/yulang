#![cfg(feature = "syntax")]
//! §2.4, §4.6, §6.5. Name resolution precedes the representation of
//! a scalar or invariant sequence center; local nominal names cannot
//! witness a builtin representation simply by sharing its spelling.
use yu_core::effect::nominal::syntax::Prelude;

#[derive(serde::Deserialize)]
struct Case {
    name: String,
    source: String,
    span: Option<String>,
    error: Option<String>,
    stdout: Option<String>,
    types: Option<Vec<(String, Option<String>)>>,
}

#[test]
fn nominal_and_dense_heads_keep_their_resolved_constructor() {
    let lib = Prelude::standard().unwrap();
    let cases: Vec<Case> =
        serde_json::from_str(include_str!("fixtures/lexical-nominal-and-dense.json")).unwrap();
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
            assert_eq!(types, case.types.unwrap(), "{}", case.name);
            assert!(types.iter().all(|(_, ty)| ty.is_some()), "{}", case.name);
            let mut out = Vec::new();
            script.run(&mut out, 65536).expect(&case.name);
            assert_eq!(out, case.stdout.unwrap().as_bytes(), "{}", case.name);
        }
    }
}
