#![cfg(feature = "syntax")]
//! §§2.4, 4b.1, 5.5. A callback permission is introduced only by the
//! resolved parameter type, not by a nominal type sharing its spelling.
use yu_core::effect::nominal::syntax::{Prelude, script::cps::Error};

#[test]
fn shadowing_sequence_names_does_not_capture_tagged_callback_parameters() {
    let lib = Prelude::standard().unwrap();
    for (head, other) in [("list", "node"), ("array", "thing")] {
        for body in ["7", "case xs[0]: :f f -> f()"] {
            let source = |name: &str| {
                format!(
                    "struct {name} 'a {{v:'a}}\nmy take(xs:{name} (:f (() -> int)))={body}\nsay:take([:f (\\() -> 7)])"
                )
            };
            let ordinary = lib
                .inspect_script(source(other).into())
                .err()
                .expect("an ordinary nominal parameter cannot receive a sequence");
            let bad = source(head);
            let error = lib
                .inspect_script(bad.clone().into())
                .err()
                .expect("shadowing must not select the sequence callback path");
            assert_eq!(error.cause, ordinary.cause, "{bad}");
            assert_eq!(error.range, ordinary.range, "{bad}");
            assert_eq!(
                lib.compile_script(bad.clone().into()).err().as_ref(),
                Some(&error),
                "{bad}"
            );
            let Err(Error::Script(direct)) = lib.compile_cps_program_at(bad.clone().into(), None)
            else {
                panic!("the CPS checker must reject the same parameter: {bad}");
            };
            assert_eq!(direct.cause, error.cause, "{bad}");
            assert_eq!(direct.range, error.range, "{bad}");
        }
    }
}

#[test]
fn tagged_sequence_arguments_preserve_the_installed_head_and_callback_permission() {
    let lib = Prelude::standard().unwrap();
    for (declaration, head) in [
        ("", "list"),
        ("", "array"),
        ("struct list 'a {v:'a}\n", "std::data::list::list"),
    ] {
        let source = format!(
            r"{declaration}pub act ask:
    our get: () -> int
my inside(a:[ask] _) = catch a: ask::get(), k -> k 1
my outside(a:[ask] _) = catch a: ask::get(), k -> k 42
my emit() = ask::get()
my permitted(xs:{head} (:f (() -> [ask] int))) = case xs[0]: :f f -> inside (f())
my protected(xs:{head} (:f (() -> int))) = case xs[0]: :f f -> inside (f())
say: outside (permitted [:f emit])
say: outside (protected [:f emit])"
        );
        let (script, program) = lib
            .compile_cps_at(source.clone().into(), None)
            .unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let mut output = Vec::new();
        script.run(&mut output, 65536).unwrap();
        assert_eq!(output, b"1\n42\n", "{source}");
        assert_eq!(program.run(65536).unwrap(), output, "{source}");
        let direct = lib.compile_cps_program_at(source.into(), None).unwrap();
        assert_eq!(direct.run(65536).unwrap(), output);
    }
}
