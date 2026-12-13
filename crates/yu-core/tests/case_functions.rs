#![cfg(feature = "syntax")]

use yu_core::{
    effect::nominal::syntax::{Cause, Diagnostic, Prelude, cases::Batch, local::Bindings},
    fatal::Exit,
    interval::{
        Base::{Bool, Int},
        Problem, Term,
        Term::{Any, Atom, Hole},
        View,
    },
    mono::{Outcome, Value},
};

fn check(src: &str, targets: impl IntoIterator<Item = Term>) -> Result<Batch, Diagnostic> {
    Prelude::standard()?.compile_cases(src.into(), targets, Problem::default())
}

fn run(batch: Batch) -> Vec<Exit<Value>> {
    batch
        .entries
        .into_iter()
        .map(|e| {
            e.map(
                |entry| match entry.image.link().unwrap().run(0, entry.input, 1) {
                    Outcome::Ok(v) => v,
                    other => panic!("unexpected {other:?}"),
                },
            )
        })
        .collect()
}

const CHOOSE: &str = "my choose v other = case v: nil -> other, just x -> x\n\
    choose (just 42) 7\nchoose nil false";

#[test]
fn the_same_body_serves_independent_calls_and_respects_shared_constraints() {
    // A lower bound alone admits Any. Pin the two upper bounds in
    // the caller to check the witness as well as the entry shapes.
    let free = check(CHOOSE, [Hole(1), Hole(2)]).unwrap();
    let bounds = Problem {
        inequalities: vec![(Hole(1), Atom(Int)), (Hole(2), Atom(Bool))],
        invariant: vec![],
    };
    let batch = Prelude::standard()
        .unwrap()
        .compile_cases(CHOOSE.into(), [Hole(1), Hole(2)], bounds)
        .unwrap();
    assert!(matches!(batch.solution.get(1).view(), View::Atom(Int)));
    assert!(matches!(batch.solution.get(2).view(), View::Atom(Bool)));
    let values = run(batch);
    assert_eq!(run(free), values);
    assert_eq!(
        values,
        [
            Exit::Return(Value::Num(42.into())),
            Exit::Return(Value::Bit(false))
        ]
    );
    let problem = Problem {
        inequalities: vec![(Hole(1), Atom(Int))],
        invariant: vec![],
    };
    let e = Prelude::standard()
        .unwrap()
        .compile_cases(CHOOSE.into(), [Hole(1), Hole(1)], problem)
        .err()
        .unwrap();
    assert_eq!(e.cause, Cause::InconsistentTypes);
}

#[test]
fn unselected_and_shadowed_arms_constrain_the_type_but_first_match_runs() {
    let bad = CHOOSE.replace("42) 7", "42) false");
    assert_eq!(
        check(&bad, [Atom(Int), Any]).err().unwrap().cause,
        Cause::InconsistentTypes
    );
    let duplicate = "my get v = case v: nil -> 7, nil -> false, just x -> x\nget nil";
    let batch = check(duplicate, [Any]).unwrap();
    assert_eq!(batch.unreachable.len(), 1);
    assert_eq!(
        duplicate[batch.unreachable[0].clone()].trim(),
        "nil -> false"
    );
    assert_eq!(run(batch), [Exit::Return(Value::Num(7.into()))]);
    assert_eq!(
        check(duplicate, [Atom(Int)]).err().unwrap().cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn shared_declaration_parameters_matter_even_across_different_tags() {
    let src = "enum pair 'a 'b = left 'a | right 'b\n\
        my pick v = case v: pair::left x -> x, pair::right _ -> false\n\
        pick (pair::right 8)";
    assert_eq!(
        run(check(src, [Atom(Bool)]).unwrap()),
        [Exit::Return(Value::Bit(false))]
    );
    let shared = src.replace("right 'b", "right 'a");
    assert_eq!(
        check(&shared, [Atom(Bool)]).err().unwrap().cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn incomplete_wrong_owner_and_unbound_cases_are_rejected() {
    let missing = CHOOSE.replace("nil -> other, ", "");
    assert_eq!(
        check(&missing, [Any, Any])
            .err()
            .unwrap()
            .constructor
            .as_deref(),
        Some("opt::nil")
    );
    for s in [
        CHOOSE.replace("nil -> other", "err y -> other"),
        CHOOSE.replace("just x -> x", "just x -> unknown"),
        CHOOSE.replace("nil -> other", "nil -> x"),
        CHOOSE.replace("just 42", "ok 42"),
        CHOOSE.replace("nil false", "nil"),
        CHOOSE.replace("nil false", "nil false 3"),
        CHOOSE.replace("v other =", "v v ="),
        CHOOSE.replace("v other =", "v builtin ="),
        CHOOSE.replace("just x -> x", "just -> 1"),
        CHOOSE.replace("nil -> other", "nil -> other::abort \"oops\""),
    ] {
        assert!(check(&s, [Any, Any]).is_err(), "{s}");
    }
    assert!(check(CHOOSE, [Any]).is_err());
    assert!(check(CHOOSE, [Any, Any, Any]).is_err());
}

#[test]
fn failure_uses_the_chosen_payload_and_extra_arguments() {
    let src = "my take v n flag = case v:\n    ok x -> x\n    err x -> builtin::abort \"index %{n}, value %{x}, flag %{flag}\"\n\
        take (ok 42) 1 false\ntake (err 7) 9 true";
    assert_eq!(
        run(check(src, [Atom(Int), Atom(Bool)]).unwrap()),
        [
            Exit::Return(Value::Num(42.into())),
            Exit::Abort("index 9, value 7, flag true".into())
        ]
    );
    for invalid in ["%{oops}", "%04{n}", "%{v}"] {
        assert!(check(&src.replace("%{n}", invalid), [Any, Any]).is_err());
    }
    let wrong = src.replace("ok x -> x", "ok x -> false");
    assert_eq!(
        check(&wrong, [Any, Atom(Int)]).err().unwrap().cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn local_entry_accepts_terminal_calls_and_preserves_explicit_handlers() {
    let scope = Prelude::standard()
        .unwrap()
        .local(
            Bindings {
                family: "var",
                handler: "run",
                factory: "var_ref",
                reader: "get",
            },
            0,
        )
        .unwrap();
    for s in [
        "builtin::abort \"empty\"",
        "my take v = case v: just x -> x, nil -> builtin::abort \"empty\"\ntake nil",
    ] {
        let result = scope
            .specialize(s.into(), Atom(Bool), Problem::default())
            .unwrap();
        assert_eq!(result.map(|_| ()), Exit::Abort("empty".into()));
        let bad = Problem {
            inequalities: vec![(Atom(Int), Atom(Bool))],
            invariant: vec![],
        };
        assert_eq!(
            scope.specialize(s.into(), Any, bad).err().unwrap().cause,
            Cause::InconsistentTypes
        );
    }
    assert!(matches!(
        scope.specialize("&a::run 7 (\\&a -> $a)".into(), Any, Problem::default()),
        Ok(Exit::Return(_))
    ));
}

// The dedicated nominal solver uses structural constraints. The recursive
// compiler projects unions. Compare both upper-bound queries and execution
// on their common fragment, including unused and shared type parameters.
#[test]
fn interval_targets_and_execution_agree_with_recursive_inference() {
    use yu_core::recursive::branch as rec;
    let lib = Prelude::standard().unwrap();
    let programs = [
        (
            "my get v = case v: nil -> 7, just n -> n",
            ["nil", "(just 1)", "(just false)"],
        ),
        (
            "my get v = case v: just a -> a, nil -> builtin::abort \"empty\"",
            ["nil", "(just 1)", "(just true)"],
        ),
        (
            "my get v = case v: ok a -> a, err b -> b",
            ["(ok 7)", "(err true)", "(ok false)"],
        ),
        (
            "my get v = case v: nil -> 1, nil -> true, just x -> x",
            ["nil", "(just false)", "(just 2)"],
        ),
        (
            "enum pair 'a = left 'a | right 'a\nmy get v = case v: pair::left x -> x, pair::right _ -> false",
            ["(pair::left 3)", "(pair::right 4)", "(pair::right true)"],
        ),
        (
            "enum pair 'a 'b = left 'a | right 'b\nmy get v = case v: pair::left x -> x, pair::right _ -> false",
            ["(pair::left 3)", "(pair::right 4)", "(pair::right true)"],
        ),
    ];
    for (definition, calls) in programs {
        for arg in calls {
            let src = format!("{definition}\nget {arg}");
            let batch = check(&src, [Any]).unwrap();
            let program = lib.compile_program(src.as_str().into()).unwrap();
            let returns = program.image().entry(0, Bool).unwrap().returns;
            for upper in [Bool, Int] {
                let accepts = match check(&src, [Atom(upper)]) {
                    Ok(_) => true,
                    Err(d) => {
                        assert_eq!(d.cause, Cause::InconsistentTypes, "{src}");
                        false
                    }
                };
                assert_eq!(
                    accepts,
                    returns == rec::Union::NEVER || returns == rec::Union::atom(upper),
                    "{src}, upper={upper:?}"
                );
            }
            let expected = run(batch).pop().unwrap().map(|v| {
                rec::Outcome::Value(match v {
                    Value::Bit(b) => rec::Value::Bit(b),
                    Value::Num(n) => rec::Value::Num(n),
                })
            });
            assert_eq!(
                program.run(0, rec::Value::Bit(false), 2),
                Some(expected),
                "{src}"
            );
        }
    }
}
