use num_bigint::BigInt;

use super::{
    Code::{IfZero, One},
    Entry::{BoolBool, BoolInt, IntBool, IntInt},
    Instr::{Call, Chain, Ret},
    LinkError,
    Operand::{Const, Input, Pred},
    Outcome::{Ok, Stuck, Timeout},
    Program,
    Value::{Bit, Num},
};

#[test]
fn duplicate_labels_are_rejected_even_for_identical_code() {
    let code = vec![(8, One(Ret(Input))), (8, One(Ret(Input)))];
    assert_eq!(
        Program::link(code, vec![]).unwrap_err(),
        LinkError::DuplicateLabel(8)
    );
}

#[test]
fn checks_every_target_even_in_unreachable_code() {
    for instr in [Call(3, Input), Chain(3, 9, Input), Chain(9, 3, Input)] {
        let code = vec![(9, IfZero(Ret(Input), instr))];
        assert_eq!(
            Program::link(code, vec![]).unwrap_err(),
            LinkError::MissingLabel {
                caller: 9,
                target: 3
            }
        );
    }
    let code = vec![(9, One(Ret(Input)))];
    assert_eq!(
        Program::link(code, vec![IntInt(9), BoolBool(1)]).unwrap_err(),
        LinkError::MissingEntry {
            entry: 1,
            target: 1
        }
    );
}

#[test]
fn entry_index_and_input_type_are_checked_before_depth() {
    let program =
        Program::link(vec![(50, One(Ret(Input)))], vec![IntInt(50), BoolInt(50)]).unwrap();
    assert_eq!(program.run(usize::MAX, Bit(true), 0), Stuck);
    assert_eq!(program.run(0, Bit(true), 0), Stuck);
    assert_eq!(program.run(1, Num(1.into()), 0), Stuck);
    assert_eq!(program.run(1, Bit(true), 0), Timeout);
    assert_eq!(program.run(1, Bit(true), 1), Ok(Num(1.into())));
}

#[test]
fn conversions_happen_at_entry_and_exit_only() {
    let program = Program::link(
        vec![
            (4, One(Ret(Input))),
            (6, One(Chain(4, 8, Const(2.into())))),
            (8, One(Ret(Pred))),
        ],
        vec![BoolBool(4), BoolInt(4), IntBool(4), BoolBool(6)],
    )
    .unwrap();
    for b in [false, true] {
        let number = Num(b.into());
        assert_eq!(program.run(0, Bit(b), 1), Ok(Bit(b)));
        assert_eq!(program.run(1, Bit(b), 1), Ok(number.clone()));
        assert_eq!(program.run(2, number, 1), Ok(Bit(b)));
    }
    for n in [-1, 2] {
        assert_eq!(program.run(2, Num(n.into()), 1), Stuck);
    }
    // A producer can return 2 internally, then its consumer returns 1.
    assert_eq!(program.run(3, Bit(false), 2), Ok(Bit(true)));
}

#[test]
fn signed_constants_and_predecessors_exceed_machine_width() {
    let big = BigInt::ONE << 511usize;
    let program = Program::link(
        vec![
            (u64::MAX, IfZero(Call(7, Const(-&big)), Call(7, Input))),
            (7, One(Ret(Pred))),
        ],
        vec![IntInt(u64::MAX)],
    )
    .unwrap();
    assert_eq!(program.run(0, Num(big.clone()), 2), Ok(Num(&big - 1)));
    assert_eq!(program.run(0, Num(0.into()), 2), Ok(Num(-&big - 1)));
    assert_eq!(program.run(0, Num((-1).into()), 2), Ok(Num((-2).into())));
}

#[test]
fn chain_children_each_get_parent_depth_minus_one() {
    let program = Program::link(
        vec![
            (4, One(Chain(5, 5, Pred))),
            (5, One(Call(6, Pred))),
            (6, One(Ret(Input))),
            (7, One(Chain(6, 5, Input))),
        ],
        vec![IntInt(4), IntInt(7)],
    )
    .unwrap();
    assert_eq!(program.run(0, Num(9.into()), 2), Timeout);
    assert_eq!(program.run(0, Num(9.into()), 3), Ok(Num(6.into())));
    // Producer succeeds at depth one, but the consumer needs depth two.
    assert_eq!(program.run(1, Num(9.into()), 2), Timeout);
    assert_eq!(program.run(1, Num(9.into()), 3), Ok(Num(8.into())));
}

#[test]
fn nested_chains_finish_the_innermost_consumer_first() {
    let program = Program::link(
        vec![
            (0, One(Chain(1, 2, Input))),
            (1, One(Chain(2, 3, Input))),
            (2, One(Ret(Pred))),
            (3, One(Ret(Const(9.into())))),
        ],
        vec![IntInt(0)],
    )
    .unwrap();
    assert_eq!(program.run(0, Num(0.into()), 3), Ok(Num(8.into())));
}

#[test]
fn deep_non_tail_recursion_uses_explicit_continuations() {
    let program = Program::link(
        vec![
            (1, IfZero(Ret(Input), Chain(1, 2, Pred))),
            (2, One(Ret(Pred))),
        ],
        vec![IntInt(1)],
    )
    .unwrap();
    let n = 100_000usize;
    assert_eq!(program.run(0, Num(n.into()), n), Timeout);
    assert_eq!(
        program.run(0, Num(n.into()), n + 1),
        Ok(Num(-BigInt::from(n)))
    );
}

#[test]
fn tail_loop_runs_until_timeout() {
    let program = Program::link(vec![(37, One(Call(37, Input)))], vec![IntInt(37)]).unwrap();
    assert_eq!(program.run(0, Num(0.into()), 100_000), Timeout);
}

#[test]
fn both_arms_take_the_first_exact_choice() {
    use super::assemble::{Dot, Draft, Part, Pick, assemble};
    let dot = |slot, argument_type| Dot {
        producer: 7,
        key: "next".into(),
        argument_type,
        slot,
    };
    let pick = |caller, site, target| Pick {
        caller,
        dot: site,
        target,
    };
    let selected = assemble(
        vec![(
            1,
            Draft::IfZero(
                Part::Pending(dot(2, 8), Input),
                Part::Pending(dot(2, 8), Pred),
            ),
        )],
        vec![
            pick(0, dot(2, 8), 10),
            pick(1, dot(3, 8), 11),
            pick(1, dot(2, 9), 12),
            pick(1, dot(2, 8), 13),
            pick(1, dot(2, 8), 14),
        ],
        vec![IntInt(1)],
    )
    .unwrap();
    assert_eq!(
        selected.code,
        [(1, IfZero(Chain(7, 13, Input), Chain(7, 13, Pred)))]
    );
}

#[test]
fn unresolved_arm_preserves_the_full_site() {
    use super::assemble::{Dot, Draft, Part, Unresolved, assemble};
    let dot = || Dot {
        producer: 7,
        key: "next".into(),
        argument_type: 9,
        slot: 1,
    };
    let err = assemble(
        vec![(
            1,
            Draft::IfZero(Part::Ready(Ret(Input)), Part::Pending(dot(), Pred)),
        )],
        vec![],
        vec![],
    )
    .unwrap_err();
    assert_eq!(
        err,
        Unresolved {
            caller: 1,
            dot: dot()
        }
    );
}
