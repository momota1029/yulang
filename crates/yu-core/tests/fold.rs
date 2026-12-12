use yu_core::effect::{
    Mark,
    fold::{
        Arm, Atom, Fold,
        Source::{Arg, Param, Unit},
        Table,
    },
};

fn op(id: u64) -> Mark {
    Mark {
        parent: 0,
        op: id,
        weight: vec![0],
    }
}

#[test]
fn a_shallow_resumption_does_not_intercept_the_next_operation() {
    let mut h = Table::from([(op(0), Arm::Resume(Param)), (op(1), Arm::Wrap(Arg, Unit))]);
    let mut f = Fold::new(&h);
    f.send(&op(0), Some(Atom::Unit));
    f.send(&op(1), Some(Atom::Int(42)));
    f.send(&op(0), Some(Atom::Unit));
    assert_eq!(f.visits(), 2);
    let outer = f.finish().unwrap_err();
    assert_eq!(outer.mark, op(1));
    assert_eq!(outer.payload, Atom::Int(42));
    h.insert(op(0), Arm::Wrap(Param, Param));
    let mut f = Fold::new(&h);
    f.send(&op(0), Some(Atom::Unit));
    f.send(&op(1), Some(Atom::Int(42)));
    f.send(&op(0), Some(Atom::Unit));
    assert_eq!(f.visits(), 3);
    assert_eq!(f.finish(), Ok(Atom::Int(42)));
}

#[test]
fn old_parameter_and_payload_are_simultaneous_and_marks_are_hygienic() {
    let h = Table::from([(op(0), Arm::Wrap(Arg, Param)), (op(1), Arm::Finish(Arg))]);
    let mut f = Fold::new(&h);
    f.send(&op(0), Some(Atom::Int(7)));
    f.send(&op(1), None);
    f.send(&op(2), None);
    assert_eq!(f.visits(), 2);
    assert_eq!(f.finish(), Ok(Atom::Input));
    let hidden = Mark {
        weight: vec![-1],
        ..op(1)
    };
    let mut f = Fold::new(&h);
    f.send(&hidden, Some(Atom::Bit(true)));
    assert_eq!(f.finish().unwrap_err().mark, hidden);
}
