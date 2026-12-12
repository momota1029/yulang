#![cfg(feature = "syntax")]

use yu_core::{
    effect::{
        Mark,
        field::{Arrow, Bound, Return},
        infer::Row,
        nominal::syntax::{
            Argument::{Effects, Value},
            Cause, FieldError, Prelude,
        },
    },
    interval::{
        Base::{Bool, Int, Str},
        Problem,
        Term::{Any, Atom, Hole},
        View,
    },
};

fn op(parent: u64, depth: i64) -> Mark {
    Mark {
        parent,
        op: 3,
        weight: vec![depth],
    }
}

#[test]
fn independent_instantiations_share_receiver_holes() {
    let prelude = Prelude::standard().unwrap();
    let state = op(1, 0);
    let args = [Effects([state.clone()].into()), Value(Hole(7))];
    let run = prelude.field("ref", "run", &args).unwrap();
    assert_eq!(run.result, Return::Unit);
    assert_eq!(
        prelude.field("ref", "get", &args).unwrap_err(),
        FieldError::UnknownField
    );
    let mut p = Problem::default();
    p.inequalities.push((Atom(Int), Hole(7)));
    for depth in [0, -1] {
        let local = op(2, depth);
        let f = Arrow {
            input: Atom(Int),
            output: Atom(Int),
        };
        assert_eq!(
            run.apply(f, [local.clone()].into(), &mut p),
            Some([state.clone(), local].into())
        );
    }
    assert_eq!(p.inequalities.len(), 5);
    assert!(matches!(p.solve().unwrap().get(7).view(), View::Atom(Int)));
    let bad = Arrow {
        input: Any,
        output: Atom(Str),
    };
    assert_eq!(run.apply(bad, Row::new(), &mut p), Some([state].into()));
    assert!(!p.is_satisfiable());
}

#[test]
fn rigid_construction_keeps_the_callback_open_even_under_a_finite_mask() {
    let args = [Effects([op(1, 0)].into()), Value(Atom(Int))];
    let field = Prelude::standard()
        .unwrap()
        .field("ref", "run", &args)
        .unwrap();
    let row = &field.effects;
    let mut body = Bound::default();
    body.fixed.insert(op(1, 0));
    body.include(row.callback());
    assert!(row.result().admits(&body));
    body.fixed.insert(op(1, -1));
    assert!(!row.result().admits(&body));
    body.mask(&[op(1, 0), op(1, -1)].into());
    assert!(row.result().admits(&body));
    assert!(!Bound::default().admits(&body));
}

#[test]
fn signature_controls_input_output_and_propagation() {
    let prelude = Prelude::load(
        "pub type pipe 'a 'b 'e with:
    struct self:
        map: ('a -> ['e, 'x, 'y] 'b) -> ['x, 'y] 'b
        absorb: ('a -> ['e, 'x, 'y] 'b) -> ['x] 'b
        closed: ('a -> ['e] 'b) -> ()"
            .into(),
    )
    .unwrap();
    let args = [
        Value(Atom(Int)),
        Value(Atom(Bool)),
        Effects([op(4, 0)].into()),
    ];
    let map = prelude.field("pipe", "map", &args).unwrap();
    let absorb = prelude.field("pipe", "absorb", &args).unwrap();
    let closed = prelude.field("pipe", "closed", &args).unwrap();
    assert_eq!(map.result, Return::Value(Atom(Bool)));
    let mut p = Problem::default();
    let f = || Arrow {
        input: Any,
        output: Atom(Bool),
    };
    let actual = || [op(4, 0), op(4, -1)].into();
    assert_eq!(map.apply(f(), actual(), &mut p), Some([op(4, -1)].into()));
    assert_eq!(absorb.apply(f(), actual(), &mut p), Some(Row::new()));
    assert_eq!(closed.apply(f(), actual(), &mut p), None);
    assert_eq!(p.inequalities.len(), 4);
    assert!(p.is_satisfiable());
    let wrong_input = Arrow {
        input: Atom(Str),
        output: Atom(Bool),
    };
    assert!(map.apply(wrong_input, Row::new(), &mut p).is_some());
    assert!(p.solve().is_none());
    assert!(!absorb.effects.result().admits(absorb.effects.callback()));
}

#[test]
fn plain_struct_uses_the_same_field_rules_without_standard_names() {
    let custom = Prelude::load(
        "pub struct store 'data 'owner:
    change: ('data -> ['local] 'data) -> ['local, 'owner] ()"
            .into(),
    )
    .unwrap();
    let args = [Value(Hole(0)), Effects([op(4, 0)].into())];
    let f = custom.field("store", "change", &args).unwrap();
    assert_eq!(
        f.effects.project([op(5, 0)].into()),
        Some([op(4, 0), op(5, 0)].into())
    );
    assert_eq!(
        custom.field("ref", "run", &args).unwrap_err(),
        FieldError::UnknownOwner
    );
    assert_eq!(
        custom.field("store", "change", &[]).unwrap_err(),
        FieldError::Arity
    );
    assert_eq!(
        custom
            .field("store", "change", &[Effects(Row::new()), Value(Any)])
            .unwrap_err(),
        FieldError::Kind(0)
    );
}

#[test]
fn unsupported_or_conflicting_declarations_never_become_partial_exports() {
    for source in [
        "pub struct box 'a:\n    same: ('a -> ['a] 'a) -> ()",
        "pub struct box 'a:\n    same: ('a -> ['x] 'a) -> ['x] ()\n    same: ('a -> 'a) -> ()",
        "pub type box 'a with:\n    struct other:\n        f: ('a -> 'a) -> ()",
        "pub struct box 'a:\n    same: ('a -> ['x] 'a) -> ['x] ()\npub enum box = nil",
        "pub enum box = nil\npub struct box 'a:\n    same: ('a -> ['x] 'a) -> ['x] ()",
    ] {
        let err = Prelude::load(source.into()).err().unwrap();
        assert!(
            matches!(err.cause, Cause::Duplicate(_) | Cause::Unsupported(_)),
            "{source}: {err:?}"
        );
    }
}
