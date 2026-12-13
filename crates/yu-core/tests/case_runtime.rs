use yu_core::{
    effect::nominal::{
        Key,
        runtime::{Error, Field, Image, LinkError, Part, Route, Tag},
    },
    fatal::Exit,
    mono::{self, Code, Entry, Instr, Operand, Scalar, Value},
};

fn program() -> Image {
    Image {
        owner: 4,
        args: vec![Scalar::Int],
        tags: vec![
            Tag {
                payload: None,
                route: Route::Abort(
                    vec![Part::Text("index ".into()), Part::Value(Field::Arg(0))].into(),
                ),
            },
            Tag {
                payload: Some(Scalar::Bool),
                route: Route::Return {
                    input: Some(Field::Payload),
                    entry: 0,
                },
            },
        ],
        code: mono::Image {
            code: vec![(41, Code::One(Instr::Ret(Operand::Input)))],
            entries: vec![Entry::BoolBool(41)],
        },
    }
}

#[test]
fn stored_code_checks_all_metadata_before_it_can_be_invoked() {
    for (route, error) in [
        (
            Route::Abort(vec![Part::Value(Field::Arg(1))].into()),
            LinkError::Slot(0),
        ),
        (
            Route::Abort(vec![Part::Value(Field::Payload)].into()),
            LinkError::Slot(0),
        ),
        (
            Route::Return {
                input: Some(Field::Payload),
                entry: 0,
            },
            LinkError::Slot(0),
        ),
        (
            Route::Return {
                input: Some(Field::Arg(0)),
                entry: 0,
            },
            LinkError::Entry(0),
        ),
        (
            Route::Return {
                input: None,
                entry: 1,
            },
            LinkError::Entry(0),
        ),
    ] {
        let mut m = program();
        m.tags[0].route = route;
        assert_eq!(m.link().unwrap_err(), error);
    }
    let mut m = program();
    m.code.entries[0] = Entry::BoolBool(77);
    assert!(matches!(
        m.link(),
        Err(LinkError::Code(mono::LinkError::MissingEntry {
            target: 77,
            ..
        }))
    ));
}

#[test]
fn invalid_frames_are_neither_yulang_failures_nor_machine_outcomes() {
    let bytes = serde_json::to_vec(&program()).unwrap();
    let m: Image = serde_json::from_slice(&bytes).unwrap();
    let p = m.link().unwrap();
    let no = Key { owner: 4, tag: 0 };
    let yes = Key { tag: 1, ..no };
    let x = Value::Bit(true);
    let args = [Value::Num((-9).into())];
    assert_eq!(p.run(no, None, &args), Ok(Exit::Abort("index -9".into())));
    assert_eq!(p.run(yes, Some(&x), &args), Ok(Exit::Return(x.clone())));
    assert_eq!(
        p.run(Key { owner: 7, ..no }, None, &args),
        Err(Error::WrongEnum)
    );
    assert_eq!(
        p.run(Key { tag: 8, ..no }, None, &args),
        Err(Error::UnknownTag)
    );
    assert_eq!(p.run(no, Some(&x), &args), Err(Error::Payload));
    assert_eq!(p.run(yes, Some(&args[0]), &args), Err(Error::Payload));
    assert_eq!(p.run(yes, None, &args), Err(Error::Payload));
    assert_eq!(p.run(no, None, &[]), Err(Error::Arity));
    assert_eq!(p.run(no, None, &[x]), Err(Error::Argument(0)));
}

#[cfg(feature = "syntax")]
mod source {
    use super::*;
    use yu_core::{
        effect::nominal::syntax::{Cause, Prelude},
        interval::{Base, Problem, Term},
        mono::Scalar::{Bool, Int},
    };

    #[test]
    fn a_single_definition_accepts_two_monomorphic_profiles() {
        let src = "my choose v other = case v: nil -> other, just x -> x";
        let f = Prelude::standard()
            .unwrap()
            .case_function(src.into())
            .unwrap();
        let just = f.key("just").unwrap();
        let nil = f.key("nil").unwrap();
        assert_eq!(f.name(), "choose");
        assert!(f.key("err").is_none());
        let a = f
            .specialize(&[Int], &[Int], Term::Atom(Base::Int), Problem::default())
            .unwrap();
        let b = f
            .specialize(&[Bool], &[Bool], Term::Atom(Base::Bool), Problem::default())
            .unwrap();
        assert_eq!(a.image.code.entries, [Entry::IntInt(0), Entry::IntInt(1)]);
        assert_eq!(
            b.image.code.entries,
            [Entry::BoolBool(0), Entry::BoolBool(1)]
        );
        let huge = Value::Num(num_bigint::BigInt::from(1) << 110);
        let p = a.image.link().unwrap();
        assert_eq!(
            p.run(just, Some(&huge), &[Value::Num(0.into())]),
            Ok(Exit::Return(huge.clone()))
        );
        assert_eq!(
            p.run(nil, None, std::slice::from_ref(&huge)),
            Ok(Exit::Return(huge))
        );
        assert_eq!(
            b.image.link().unwrap().run(nil, None, &[Value::Bit(true)]),
            Ok(Exit::Return(Value::Bit(true)))
        );
        for (params, args) in [(&[][..], &[Int][..]), (&[Int][..], &[][..])] {
            assert_eq!(
                f.specialize(params, args, Term::Any, Problem::default())
                    .err()
                    .unwrap()
                    .cause,
                Cause::Arity
            );
        }
    }

    #[test]
    fn every_arm_constrains_generation_and_only_one_entry_survives() {
        let src = "my take r i = case r: ok x -> x, err y -> builtin::abort \"bad %{y} at %{i}\", err _ -> false";
        let f = Prelude::standard()
            .unwrap()
            .case_function(src.into())
            .unwrap();
        assert_eq!(f.unreachable().len(), 1);
        assert_eq!(
            f.specialize(
                &[Int, Bool],
                &[Int],
                Term::Atom(Base::Int),
                Problem::default()
            )
            .err()
            .unwrap()
            .cause,
            Cause::InconsistentTypes
        );
        let m = f
            .specialize(&[Int, Bool], &[Int], Term::Any, Problem::default())
            .unwrap()
            .image;
        assert_eq!(m.code.entries, [Entry::IntInt(0)]);
        let p = m.link().unwrap();
        assert_eq!(
            p.run(
                f.key("err").unwrap(),
                Some(&Value::Bit(true)),
                &[Value::Num(20.into())]
            ),
            Ok(Exit::Abort("bad true at 20".into()))
        );
    }
}
