use num_bigint::BigInt;
use yu_core::fatal::{Exit, index};

#[test]
fn success_borrows_an_element_and_failure_cannot_enter_the_next_computation() {
    let xs = [4, 5];
    assert_eq!(index(&xs, &1.into()), Exit::Return(&5));
    let huge = BigInt::from(1) << 100usize;
    for n in [(-1).into(), 2.into(), huge.clone(), -huge] {
        let result = index(&xs, &n).map(|_| panic!("continued after an invalid index"));
        assert_eq!(
            result,
            Exit::<()>::Abort(format!("index {n} out of bounds for length 2").into())
        );
    }
    assert!(matches!(index::<bool>(&[], &0.into()), Exit::Abort(_)));
}

#[cfg(feature = "syntax")]
mod source {
    use super::*;
    use yu_core::{
        effect::nominal::syntax::{
            Cause, Prelude,
            local::{Bindings, Program},
        },
        interval::{Base, Problem, Term},
        mono::{Outcome, Value},
    };

    const LIB: &str = include_str!("../../../lib/std/prelude.yu");
    const IGNORED: &str = "my r = ref { run: \\_ -> () }\nr.get()";
    fn compile(lib: &Prelude, text: &str, expected: Term) -> Result<Exit<Program>, Cause> {
        lib.local(
            Bindings {
                family: "var",
                handler: "run",
                factory: "var_ref",
                reader: "get",
            },
            5,
        )?
        .specialize(text.into(), expected, Problem::default())
        .map_err(|e| e.cause)
    }

    fn run(lib: &Prelude, text: &str) -> Exit<Outcome> {
        compile(lib, text, Term::Any)
            .unwrap()
            .map(|p| p.image.link().unwrap().run(0, p.initial, 1))
    }

    #[test]
    fn skipping_the_callback_executes_the_failure_written_after_the_call() {
        let message = "ref.get: run returned without calling the callback";
        assert_eq!(
            run(Prelude::standard().unwrap(), IGNORED),
            Exit::Abort(message.into())
        );
        let custom = Prelude::load(LIB.replace(message, "no value").into()).unwrap();
        assert_eq!(run(&custom, IGNORED), Exit::Abort("no value".into()));
        assert!(Prelude::load(LIB.replace("builtin::abort", "unknown::abort").into()).is_err());
        assert!(Prelude::load(LIB.replace("builtin::abort", "builtin::negate").into()).is_err());
        assert_eq!(
            run(&custom, "my $r = 7\n$r"),
            Exit::Return(Outcome::Ok(Value::Num(7.into())))
        );
    }

    #[test]
    fn first_callback_escapes_but_types_of_all_calls_are_checked() {
        let lib = Prelude::standard().unwrap();
        let src = "my r = ref { run: \\f -> { f true; f 7; () } }\nr.get()";
        assert_eq!(run(lib, src), Exit::Return(Outcome::Ok(Value::Bit(true))));
        assert_eq!(
            compile(lib, src, Term::Atom(Base::Bool)).err(),
            Some(Cause::InconsistentTypes)
        );
        assert!(compile(lib, &src.replace("f 7", "other 7"), Term::Any).is_err());
        assert!(compile(lib, "my r = ref { run: \\nil -> () }; r.get()", Term::Any).is_err());
        assert!(compile(lib, &src.replace("f 7; ()", "f 7"), Term::Any).is_err());
        assert!(compile(lib, &src.replace("\\f", "\\_"), Term::Any).is_err());
    }

    #[test]
    fn indices_resolve_the_imported_prefix_and_check_even_skipped_elements() {
        let lib = Prelude::standard().unwrap();
        assert_eq!(
            run(lib, "[10, 20][1]"),
            Exit::Return(Outcome::Ok(Value::Num(20.into())))
        );
        assert_eq!(
            run(lib, "[10, 20][-1]"),
            Exit::Abort("index -1 out of bounds for length 2".into())
        );
        assert_eq!(
            compile(lib, "[true, 1][99]", Term::Atom(Base::Int)).err(),
            Some(Cause::InconsistentTypes)
        );
        let plain = Prelude::default()
            .compile_index("[7][0]".into(), 8, Term::Any, Problem::default())
            .unwrap();
        assert!(matches!(plain, Exit::Return(_)));
        let moved = Prelude::load(LIB.replace("prefix (-)", "prefix (~)").into()).unwrap();
        assert_eq!(
            run(&moved, "[1][~3]"),
            Exit::Abort("index -3 out of bounds for length 1".into())
        );
        assert!(compile(&moved, "[1][-3]", Term::Any).is_err());
    }
}
