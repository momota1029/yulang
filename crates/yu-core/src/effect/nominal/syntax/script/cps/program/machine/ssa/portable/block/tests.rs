use super::*;

pub(super) fn plan(tail: &[Op]) -> Plan {
    let entry = [
        Op::Index,
        Op::Constant(2),
        Op::Constant(1),
        Op::Binary(Arithmetic::Mul, 0, 1),
        Op::Binary(Arithmetic::Add, 3, 2),
        Op::Read(0, 3),
        Op::Read(0, 4),
    ];
    Plan {
        nodes: entry
            .into_iter()
            .chain(tail.iter().copied())
            .map(|op| Node {
                op,
                kind: Kind::Int,
            })
            .collect(),
        ..Plan::default()
    }
}

pub(super) fn bind(plan: &Plan) -> Option<(Block, Prepared)> {
    let p = prepare(plan)?;
    let views = [columns::View::Words(&[0, 0])];
    let (_, slots) = pair_prefix(plan, &p, &views, 0, 1)?;
    Some((Block::bind(plan, &p, slots)?, p))
}

#[test]
fn final_subtraction_reads_the_old_accumulator() {
    let mut p = plan(&[
        Op::State(0),
        Op::Binary(Arithmetic::Mul, 5, 6),
        Op::Binary(Arithmetic::Sub, 8, 7),
    ]);
    p.outputs.push(9);
    let (block, prepared) = bind(&p).unwrap();
    let mut state = [11];
    let rows = [[3, 4], [7, -2]];
    assert!(matches!(
        block.run(&rows, &prepared.initial, &mut state, &mut []),
        Some(Outcome::Done)
    ));
    assert_eq!(state, [-15]);
}

#[test]
fn simultaneous_transfers_and_unused_checks() {
    let mut p = plan(&[
        Op::State(0),
        Op::State(1),
        Op::Binary(Arithmetic::Add, 5, 6),
    ]);
    p.outputs = vec![8, 7];
    let (block, prepared) = bind(&p).unwrap();
    let mut state = [1, 2];
    let run =
        |rows: &[[i64; 2]], state: &mut [i64]| block.run(rows, &prepared.initial, state, &mut []);
    assert!(run(&[[3, 4], [i64::MAX, 1]], &mut state).is_none());
    assert_eq!(state, [1, 2]);
    assert!(matches!(run(&[[3, 4]], &mut state), Some(Outcome::Done)));
    assert_eq!(state, [2, 1]);
}

#[test]
fn map_reads_the_current_uniform_values() {
    let mut p = plan(&[
        Op::Input(0),
        Op::Binary(Arithmetic::Sub, 6, 7),
        Op::Divide(real::IntegerDivision::Quotient, 5, 8),
    ]);
    p.mapped.extend([9, 8, 5]);
    let (block, prepared) = bind(&p).unwrap();
    let mut values = prepared.initial.to_vec();
    let mut output = [0; 6];
    values[7] = 1;
    let rows = [[-9, 3], [10, 4]];
    assert!(matches!(
        block.run(&rows, &values, &mut [], &mut output),
        Some(Outcome::Done)
    ));
    assert_eq!(output, [-4, 2, -9, 3, 3, 10]);
    values[7] = 4;
    assert!(block.run(&rows, &values, &mut [], &mut output).is_none());
}

#[test]
fn live_addresses_need_the_full_interpreter() {
    for id in [0, 3, 4] {
        let mut p = plan(&[]);
        p.mapped.push(id);
        assert!(bind(&p).is_none());
        let mut p = plan(&[Op::Binary(Arithmetic::Sub, 5, id)]);
        p.mapped.push(7);
        assert!(bind(&p).is_none());
    }
}

#[test]
fn a_comparison_routes_the_live_parameter_and_only_checks_its_own_edge() {
    let mut p = plan(&[
        Op::State(0), // 7
        Op::Binary(Arithmetic::Less, 5, 6),
        Op::If(8, 11),
        Op::Binary(Arithmetic::Add, 7, 5),
        Op::Else(13),
        Op::Binary(Arithmetic::Sub, 7, 6),
        Op::End,
        Op::Phi(8, 10, 12),
    ]);
    p.nodes[8].kind = Kind::Bit;
    p.outputs.push(14);
    let (block, prepared) = bind(&p).unwrap();
    let mut state = [7];
    // The addition on the second row would overflow if taken.
    assert!(matches!(
        block.run(
            &[[3, 4], [i64::MAX, 1]],
            &prepared.initial,
            &mut state,
            &mut []
        ),
        Some(Outcome::Done)
    ));
    assert_eq!(state, [9]);
    assert!(
        block
            .run(
                &[[4, 6], [i64::MAX - 1, i64::MAX]],
                &prepared.initial,
                &mut state,
                &mut []
            )
            .is_none()
    );
    assert_eq!(state, [9]);
    p.nodes[12].op = Op::Binary(Arithmetic::Add, 7, 3);
    assert!(bind(&p).is_none());
}

#[test]
fn the_equality_test_and_two_edge_arguments_are_live_after_the_join() {
    let mut p = plan(&[
        Op::Binary(Arithmetic::Eq, 5, 6), // 7
        Op::If(7, 9),
        Op::Else(10),
        Op::End,
        Op::Phi(7, 5, 6),
        Op::Constant(0),
        Op::Phi(7, 12, 5),
    ]);
    p.nodes[7].kind = Kind::Bit;
    p.mapped.extend([11, 13]);
    let (block, prepared) = bind(&p).unwrap();
    let mut out = [0; 4];
    assert!(matches!(
        block.run(&[[3, 4], [6, 6]], &prepared.initial, &mut [], &mut out),
        Some(Outcome::Done)
    ));
    assert_eq!(out, [4, 3, 6, 0]);
    p.mapped.clear();
    p.mapped.push(7);
    let (block, prepared) = bind(&p).unwrap();
    let mut bits = [0; 2];
    assert!(matches!(
        block.run(&[[3, 4], [6, 6]], &prepared.initial, &mut [], &mut bits),
        Some(Outcome::Done)
    ));
    assert_eq!(bits, [0, 1]);
    p.nodes.push(Node {
        kind: Kind::Bit,
        op: Op::Require(7),
    });
    assert!(bind(&p).is_none());
}
