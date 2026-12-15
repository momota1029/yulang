#![cfg(feature = "syntax")]
//! §4.2, §4.6. A user-defined run must respect the declared callback type.
use yu_core::effect::nominal::syntax::{Cause, Prelude};

#[test]
fn custom_reference_annotations_constrain_all_callback_arguments() {
    let lib = Prelude::standard().unwrap();
    for source in [
        r#"{my r: ref 'e str = R; r.get()}"#,
        r#"pub r: ref 'e str = R
r.get()"#,
        r#"{my raw = R; my r: ref _ str = raw; r.get()}"#,
        r#"pub read () = {my r: ref 'e str = R; r.get()}
read()"#,
        r#"pub make (): ref _ str = R
make().get()"#,
        r#"pub read (r: ref 'e str) = r.get()
read (R)"#,
    ] {
        let good = source.replace('R', r#"ref {run: \f -> { f "hello"; () }}"#);
        let script = lib.compile_script(good.into()).unwrap();
        assert_eq!(script.run(&mut vec![], 100).unwrap(), [r#""hello""#]);
        for run in [r#"\f -> { f 42; () }"#, r#"\f -> { f "hello"; f 42; () }"#] {
            let bad = source.replace('R', &format!("ref {{run: {run}}}"));
            assert_eq!(
                lib.inspect_script(bad.clone().into())
                    .err()
                    .map(|e| e.cause),
                Some(Cause::InconsistentTypes),
                "{bad}"
            );
            assert_eq!(
                lib.compile_script(bad.clone().into())
                    .err()
                    .map(|e| e.cause),
                Some(Cause::InconsistentTypes),
                "{bad}"
            );
        }
    }
}

#[test]
fn checks_do_not_depend_on_reading_the_reference() {
    let lib = Prelude::standard().unwrap();
    for source in [
        r#"{my r: ref _ str = ref {run: \f -> {f 42; ()}}; 1}"#,
        r#"pub unused () = {my r: ref 'e str = ref {run: \f -> {f 42; ()}}; 1}
0"#,
        r#"{my $x = 42; my r: ref _ str = ref {run: \f -> &x = f $x}; 1}"#,
        r#"{my $x = 42; my r: ref _ str = &x; 1}"#,
    ] {
        assert_eq!(
            lib.compile_script(source.into()).err().map(|e| e.cause),
            Some(Cause::InconsistentTypes),
            "{source}"
        );
    }
}

#[test]
fn custom_callback_converts_on_both_crossings_and_keeps_the_escape() {
    let lib = Prelude::standard().unwrap();
    let src = r#"{my r: ref _ float = ref {run: \f -> {f 42; ()}}; r.get()}
{my $x = 0.0; my r: ref _ float = ref {run: \f -> &x = f 3}; r.update (\_ -> 8); $x}"#;
    let script = lib.compile_script(src.into()).unwrap();
    assert_eq!(script.run(&mut vec![], 100).unwrap(), ["42.0", "8.0"]);

    let ignored = lib
        .compile_script(r#"{my r: ref _ str = ref {run: \_ -> ()}; r.get()}"#.into())
        .unwrap();
    assert!(matches!(ignored.run(&mut vec![], 100),
        Err(yu_core::effect::nominal::syntax::script::RunError::Abort(m))
            if &*m == "ref.get: run returned without calling the callback"));
}

#[test]
fn row_holes_are_independent_and_declared_rows_keep_their_effects() {
    let src = r"pub act ask:
    pub get: () -> int
pub make (): ref _ int = ref {run: \f -> { f (ask::get()); () }}
pub read () = (make()).get()
pub fst (x: ref _ str) (y: ref _ int) = x.get()
pub linked (x: ref 'e str) (y: ref 'e int) = x.get()";
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types[0].1.as_deref(), Some("() -> ref '[ask] int"));
    assert_eq!(types[1].1.as_deref(), Some("() -> [ask] int"));
    assert_eq!(
        types[2].1.as_deref(),
        Some("ref 'e str -> ref 'e1 int -> ['e] str")
    );
    assert_eq!(
        types[3].1.as_deref(),
        Some("ref 'e str -> ref 'e1 int -> ['e, 'e1] str")
    );
}
