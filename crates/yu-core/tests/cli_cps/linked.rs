//! A source module reuses the checked declaration positions. Exercise
//! selection itself so a fallback cannot hide a missing lexical binding.
use std::path::Path;
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunTarget, ScriptError},
};

fn compare(text: &str, file: Option<&Path>, depth: usize) -> (String, Result<(), ScriptError>) {
    let lib = Prelude::standard().unwrap();
    let mut reference = Vec::new();
    let expected = lib
        .run_at(text.into(), file, &mut reference, depth, Host::Preview, &[])
        .map(drop);
    let mut actual = Vec::new();
    let mut selected = false;
    let result = lib
        .run_selected(text.into(), file, false, true, |target| {
            let RunTarget::Registers(p) = target else {
                panic!("missing linked lowering for {text}")
            };
            assert!(!selected);
            selected = true;
            p.run_to(&mut actual, depth)?;
            Ok(Vec::new())
        })
        .map(drop);
    assert!(selected, "{text}: {result:?}");
    assert_eq!(format!("{result:?}"), format!("{expected:?}"), "{text}");
    assert_eq!(actual, reference);
    (String::from_utf8(actual).unwrap(), result)
}

#[test]
fn declarations_reexports_and_local_parameters_keep_their_own_scopes() {
    for (text, expected) in [
        (
            r#"mod a:
    pub x = {say "once"; 42}
    my x=false
mod b:
    pub use a::x as answer
pub use b::answer
say: (answer,b::answer,a::x)"#,
            "once\n(42, 42, 42)\n",
        ),
        (
            r#"mod data:
    pub n = 3
    pub mul x y = n*x*y
    my n = 4
    pub later x = n*x
use data::mul as local
my f mul x=mul x
my n = 12
say: (f (local 2) 5,data::later 10,n)"#,
            "(30, 40, 12)\n",
        ),
        (
            r#"mod a:
    pub k=2
mod b:
    use a::*
    pub x=k*4
say: b::x"#,
            "8\n",
        ),
        (
            r#"mod std:
    pub mod data:
        pub mod list:
            pub not_exported() = 7
say: std::data::list::not_exported()"#,
            "7\n",
        ),
        (
            r#"mod stats:
    my sum xs = xs.fold 0.0 (\x y -> x+y)
    pub mean xs = sum xs / builtin::length xs
say: stats::mean [1.0,2.0,3.0]"#,
            "2.0\n",
        ),
    ] {
        let (output, result) = compare(text, None, 30);
        result.unwrap();
        assert_eq!(output, expected);
    }
}

#[test]
fn a_module_call_observes_the_depth_boundary_and_keeps_earlier_output() {
    let text = r#"mod a:
    pub f n=if n==0: 0 else: n+f(n-1)
say 1
say: a::f 4"#;
    for depth in [1, 4, 5, 6] {
        let (output, result) = compare(text, None, depth);
        if depth < 5 {
            assert!(matches!(result, Err(ScriptError::Runtime(_))));
            assert_eq!(output, "1\n");
        } else {
            result.unwrap();
            assert_eq!(output, "1\n10\n");
        }
    }
    let (output, result) = compare(
        r#"mod a:
    pub x = {say 4; 5}
say: a::x
builtin::abort "stop""#,
        None,
        30,
    );
    assert!(matches!(result, Err(ScriptError::Runtime(_))));
    assert_eq!(output, "4\n5\n");
}

#[test]
fn a_linked_nominal_declaration_stays_on_the_script_before_the_first_write() {
    let lib = Prelude::standard().unwrap();
    let mut out = Vec::new();
    lib.run_selected(
        r#"mod a:
    pub struct point { x:int }
    pub make n = point {x:n,}
say "first"
say: (a::make 6).x"#
            .into(),
        None,
        false,
        true,
        |target| {
            let RunTarget::Script(s, _) = target else {
                panic!("need nominal module identities")
            };
            assert!(out.is_empty());
            s.run_with_host(&mut out, 100, Host::Preview)
        },
    )
    .unwrap();
    assert_eq!(out, b"first\n6\n");
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn a_sibling_module_is_linked_once_from_the_checked_revision() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("main.yu");
    let sibling = dir.path().join("helper.yu");
    std::fs::write(&sibling, r#"pub x = {say "load"; 42}"#).unwrap();
    let mut out = Vec::new();
    let lib = Prelude::standard().unwrap();
    let text = "mod helper;\nsay: helper::x";
    lib.run_selected(text.into(), Some(&file), false, true, |target| {
        let RunTarget::Registers(p) = target else {
            panic!("expected a linked module")
        };
        std::fs::write(&sibling, "pub x = 99").unwrap();
        p.run_to(&mut out, 100)?;
        Ok(vec![])
    })
    .unwrap();
    assert_eq!(out, b"load\n42\n");
    let (next, status) = compare(text, Some(&file), 100);
    status.unwrap();
    assert_eq!(next, "99\n");
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn statistics_module_keeps_numeric_calls_and_private_quadrature_data() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let file =
                Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/statistics-client.yu");
            let (out, result) = compare(
                "mod fit_stats;\nsay (fit_stats::probability 0.0, fit_stats::root 4.0)",
                Some(&file),
                1000,
            );
            result.unwrap();
            assert_eq!(out, "(0.5, 2.0)\n");
            let (out, result) = compare(
                r#"use mod fit_stats::*
my scores = [-2.0,0.0,2.0,5.0]
say (scores.fold 0.0 (\acc x -> acc+probability x))
say (area 5 1.0)"#,
                Some(&file),
                1000,
            );
            result.unwrap();
            assert_eq!(out.lines().count(), 2);
        })
        .unwrap()
        .join()
        .unwrap();
}
