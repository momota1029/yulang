#![cfg(feature = "syntax")]

use yu_core::{
    effect::{
        Mark,
        field::{Return, callbacks::Calls},
        nominal::syntax::{
            Argument::{Effects, Value},
            Cause, Diagnostic, Prelude, Receiver,
        },
    },
    interval::{
        Base::{Bool, Int},
        Problem,
        Term::{Any, Atom, Hole},
        View,
    },
    mono::{
        Entry, Outcome,
        Value::{Bit, Num},
    },
};

fn check(source: &str) -> Result<Calls, Diagnostic> {
    let op = Mark {
        parent: 17,
        op: 0,
        weight: vec![-1],
    };
    let receiver = Receiver {
        binding: "&r",
        owner: "ref",
        args: &[Effects([op].into()), Value(Hole(7))],
    };
    let mut problem = Problem::default();
    problem.inequalities.push((Hole(7), Atom(Int)));
    Prelude::standard()?.compile_callbacks(source.into(), receiver, problem)
}

#[test]
fn scalar_updates_compile_once_and_preserve_the_receiver_effect() {
    let calls = check("&r.run (\\v -> v)\n&r.run \\_ -> 42\n&r.run(\\n -> n)").unwrap();
    assert_eq!(calls.slots().collect::<Vec<_>>(), vec![0, 0, 0]);
    assert_eq!(calls.result(), Some(&Return::Unit));
    assert!(matches!(calls.solution().get(7).view(), View::Atom(Int)));
    assert_eq!(
        calls.effects(),
        &[Mark {
            parent: 17,
            op: 0,
            weight: vec![-1]
        }]
        .into()
    );
    let image = calls.image().unwrap();
    assert_eq!(image.code.len(), 2);
    assert_eq!(
        image.entries,
        vec![Entry::IntInt(0), Entry::IntInt(1), Entry::IntInt(0)]
    );
    let program = image.link().unwrap();
    #[cfg(feature = "jit")]
    let native = program.jit().unwrap();
    let mut state = Num(7.into());
    for (i, n) in [7, 42, 42].into_iter().enumerate() {
        let expected = Outcome::Ok(Num(n.into()));
        let actual = program.run(i, state.clone(), 1);
        assert_eq!(actual, expected);
        #[cfg(feature = "jit")]
        assert_eq!(native.run(i, state, 1), actual);
        let Outcome::Ok(v) = actual else {
            unreachable!()
        };
        state = v;
    }
}

#[test]
fn resolved_layout_and_abi_follow_the_replacement_module() {
    let module = Prelude::load(
        "pub struct chain 'x 'y:
    left: ('x -> ['r] 'x) -> ['r] 'x
    right: ('y -> ['r] 'y) -> ['r] 'y
    check: ('x -> ['r] 'y) -> ['r] 'y
    count: ('y -> ['r] 'x) -> ['r] 'x"
            .into(),
    )
    .unwrap();
    let args = [Value(Atom(Int)), Value(Atom(Bool))];
    let rx = || Receiver {
        binding: "c",
        owner: "chain",
        args: &args,
    };
    let calls = module
        .compile_callbacks(
            "c.right \\z -> z\nc.left \\z -> z\nc.count \\_ -> 100\nc.check \\_ -> true".into(),
            rx(),
            Problem::default(),
        )
        .unwrap();
    assert_eq!(calls.slots().collect::<Vec<_>>(), vec![1, 0, 3, 2]);
    assert_eq!(calls.result(), Some(&Return::Value(Atom(Bool))));
    assert!(calls.effects().is_empty());
    let image = calls.image().unwrap();
    assert_eq!(image.code.len(), 3);
    assert_eq!(
        image.entries,
        vec![
            Entry::BoolBool(0),
            Entry::IntInt(0),
            Entry::BoolInt(1),
            Entry::IntBool(2)
        ]
    );
    let program = image.link().unwrap();
    #[cfg(feature = "jit")]
    let native = program.jit().unwrap();
    for (i, (x, y)) in [
        (Bit(false), Bit(false)),
        (Num(8.into()), Num(8.into())),
        (Bit(true), Num(100.into())),
        (Num(3.into()), Bit(true)),
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(program.run(i, x.clone(), 1), Outcome::Ok(y.clone()));
        #[cfg(feature = "jit")]
        assert_eq!(native.run(i, x, 1), Outcome::Ok(y));
    }
    let err = module
        .compile_callbacks("c.check \\v -> v".into(), rx(), Problem::default())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[test]
fn rejected_or_unresolved_callbacks_do_not_produce_scalar_code() {
    for source in [
        "&r.run \\_ -> true\n&r.run \\_ -> 42",
        "&r.run \\_ -> 42\n&r.run \\_ -> true",
    ] {
        assert_eq!(check(source).err().unwrap().cause, Cause::InconsistentTypes);
    }
    let err = check("&r.missing \\x -> x").err().unwrap();
    assert_eq!(err.cause, Cause::Unknown("missing".into()));
    assert_eq!(err.range, 2..10);
    assert_eq!(
        check("&other.run \\x -> x").err().unwrap().cause,
        Cause::Unknown("&other".into())
    );
    assert!(check("&r.run \\x -> free").is_err());
    let receiver = Receiver {
        binding: "r",
        owner: "ref",
        args: &[Effects(Default::default()), Value(Any)],
    };
    let calls = Prelude::standard()
        .unwrap()
        .compile_callbacks("r.run \\x -> x".into(), receiver, Problem::default())
        .unwrap();
    assert_eq!(calls.image(), Err(0));
}

#[test]
fn only_the_callback_is_specialized_and_only_with_evidence() {
    let module = Prelude::standard().unwrap();
    let args = [Effects(Default::default()), Value(Hole(8))];
    let rx = Receiver {
        binding: "r",
        owner: "ref",
        args: &args,
    };
    // The update supplies Bool ≤ T. A read requiring Bool supplies
    // T ≤ Bool. The lower bound alone still permits T = any.
    let mut ambient = Problem::default();
    ambient.inequalities.push((Hole(8), Atom(Bool)));
    let calls = module
        .compile_callbacks("r.run \\_ -> true".into(), rx, ambient)
        .unwrap();
    assert!(matches!(calls.solution().get(8).view(), View::Atom(Bool)));
    let image = calls.image().unwrap();
    assert_eq!(image.entries, vec![Entry::BoolBool(0)]);
    let rx = Receiver {
        binding: "r",
        owner: "ref",
        args: &args,
    };
    let calls = module
        .compile_callbacks("r.run \\x -> x".into(), rx, Problem::default())
        .unwrap();
    assert!(matches!(calls.solution().get(8).view(), View::Any));
    assert_eq!(calls.image(), Err(0));
}

#[test]
fn a_write_without_an_upper_bound_is_not_a_scalar_input_guarantee() {
    let args = [Effects(Default::default()), Value(Hole(8))];
    let rx = Receiver {
        binding: "r",
        owner: "ref",
        args: &args,
    };
    let calls = Prelude::standard()
        .unwrap()
        .compile_callbacks("r.run \\_ -> true".into(), rx, Problem::default())
        .unwrap();
    assert!(matches!(calls.solution().get(8).view(), View::Any));
    assert_eq!(calls.image(), Err(0));
}
