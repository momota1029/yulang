use super::super::{
    Arithmetic::*,
    Kind, Op, V,
    tests::{bind, plan},
};
use super::*;
use IntegerDivision::*;

fn rows() -> V {
    let x = Progression {
        first: 1700,
        step: -31,
        division: Some((Remainder, -257)),
    };
    let y = Progression {
        first: -257,
        step: 7,
        division: Some((Quotient, 11)),
    };
    V::pair_series([x, y], 257)
}

#[test]
fn final_division_uses_original_order_and_current_uniform() {
    let owner = rows();
    let rows = owner.pair_rows().unwrap().slice(5..185).unwrap();
    let dense = rows.contiguous().unwrap();
    for op in [Quotient, Remainder] {
        let mut p = plan(&[
            Op::State(0),
            Op::Input(0),
            Op::Binary(Mul, 5, 6),
            Op::Binary(Sub, 7, 9),
            Op::Divide(op, 10, 8),
        ]);
        p.outputs.push(11);
        let (block, prepared) = bind(&p).unwrap();
        let mut values = prepared.initial.to_vec();
        for d in [-19, -1, 1, 7, i64::MIN] {
            values[8] = d;
            for seed in [593, -441] {
                let mut expected = [seed];
                block.run(dense, &values, &mut expected, &mut []).unwrap();
                assert_eq!(block.reduce_series(rows, &values, seed), Some(expected[0]));
            }
        }
        values[8] = 0;
        assert_eq!(block.reduce_series(rows, &values, 0), None);
        values[8] = -1;
        assert_eq!(block.reduce_series(rows, &values, i64::MIN), None);
        assert_eq!(block.reduce_series(rows, &values, i64::MAX - 10), None);
        // Never treat a state, a row field or a temporary as a constant.
        for slot in [5, 6, 7, 9, 10] {
            p.nodes[11].op = Op::Divide(op, 10, slot);
            let (block, _) = bind(&p).unwrap();
            values[slot] = 3;
            assert_eq!(block.reduce_series(rows, &values, 0), None);
        }
    }
}

#[test]
fn comparisons_keep_both_row_fields_and_phi_sources_distinct() {
    let owner = rows();
    let rows = owner.pair_rows().unwrap().slice(16..203).unwrap();
    for cmp in [Less, Greater, Eq] {
        for rhs in [5, 8] {
            let mut p = plan(&[
                Op::State(0),
                Op::Input(0),
                Op::Binary(cmp, 6, rhs),
                Op::If(9, 13),
                Op::Binary(Mul, 5, 5),
                Op::Binary(Add, 7, 11),
                Op::Else(15),
                Op::Binary(Sub, 7, 6),
                Op::End,
                Op::Phi(9, 12, 14),
            ]);
            p.nodes[9].kind = Kind::Bit;
            p.outputs.push(16);
            let (block, prepared) = bind(&p).unwrap();
            let mut values = prepared.initial.to_vec();
            for c in [-1, 0, 16, 55] {
                values[8] = c;
                let mut expected = [-33];
                block
                    .run(rows.contiguous().unwrap(), &values, &mut expected, &mut [])
                    .unwrap();
                assert_eq!(block.reduce_series(rows, &values, -33), Some(expected[0]));
            }
        }
    }
}

#[test]
fn growth_on_one_edge_can_overflow_a_discarded_value_on_the_other() {
    let mut p = plan(&[
        Op::State(0),
        Op::Input(0),
        Op::Binary(Less, 5, 6),
        Op::If(9, 12),
        Op::Binary(Add, 7, 5),
        Op::Else(14),
        Op::Binary(Add, 7, 8),
        Op::End,
        Op::Phi(9, 11, 7),
    ]);
    p.nodes[9].kind = Kind::Bit;
    p.outputs.push(15);
    let (block, prepared) = bind(&p).unwrap();
    let mut values = prepared.initial.to_vec();
    let x = Progression {
        first: 10,
        step: 0,
        division: None,
    };
    let y = Progression {
        first: 109,
        step: -1,
        division: None,
    };
    let owner = V::pair_series([x, y], 100);
    let rows = owner.pair_rows().unwrap();
    values[8] = 40;
    assert_eq!(block.reduce_series(rows, &values, 0), Some(990));
    values[8] = i64::MAX - 500;
    assert_eq!(block.reduce_series(rows, &values, 0), None);
    let mut state = [0];
    assert!(
        block
            .run(rows.contiguous().unwrap(), &values, &mut state, &mut [])
            .is_none()
    );
    assert_eq!(state, [0]);
    // The same unsafe edge, never taken, cannot cause an error.
    let prefix = rows.slice(0..99).unwrap();
    assert_eq!(block.reduce_series(prefix, &values, 0), None);
    block
        .run(prefix.contiguous().unwrap(), &values, &mut state, &mut [])
        .unwrap();
    assert_eq!(state, [990]);
}
