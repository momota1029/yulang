use super::*;
use real::{Guarded, Op, Plan, inputs};

// Compare i+k*j with 3 and choose between two scaled integer
// expressions. Both k and the scale are runtime captures.
fn conditional(test: Arithmetic, other: Op) -> Kernel {
    use Arithmetic::*;
    let plan = Guarded {
        inputs: Box::new([1, 2, 9].map(|pos| inputs::Input {
            path: inputs::Path::Up(u32::from(pos)),
            kind: inputs::Kind::Value(pos),
        })),
        code: Plan {
            ops: Box::new([
                Op::Binary(3, Mul, 0, 2),
                Op::Binary(4, Add, 1, 3),
                Op::Integer(5, 3),
                Op::Binary(6, test, 4, 5),
                Op::Unless(6, 9),
                Op::Binary(7, Sub, 4, 5),
                Op::Binary(8, Mul, 9, 7),
                Op::Copy(10, 8),
                Op::Jump(12),
                Op::Binary(11, Sub, 1, 0),
                other,
                Op::Copy(10, 12),
            ]),
            outputs: Box::new([10]),
            tuple: false,
        },
    };
    let mut words = [Word::Int(0); real::SLOTS];
    words[9] = Word::Float(0);
    Kernel::lower(&plan, &words, None, Kind::Int, Some(1)).unwrap()
}

fn rectangle() -> Grid<'static> {
    Grid {
        rows: Axis::Range(-9),
        cols: Axis::Range(-5),
        columns: SmallVec::new(),
        height: 23,
        width: 141,
    }
}

#[test]
fn both_slope_signs_and_equalities_match_the_block_interpreter_bit_for_bit() {
    let grid = rectangle();
    let mut vm = Workspace::default();
    for op in [Arithmetic::Less, Arithmetic::Greater, Arithmetic::Eq] {
        for other in [
            Op::Binary(12, Arithmetic::Mul, 11, 9),
            Op::Literal(12, 0x7ff8_0000_0000_abcd),
        ] {
            let code = conditional(op, other);
            for (k, scale) in [
                (-2, -0.1f64),
                (-1, -0.0),
                (0, f64::MAX),
                (1, 0.1),
                (3, -1.0),
            ] {
                let mut env = [0; real::SLOTS];
                env[2] = k;
                env[9] = scale.to_bits() as i64;
                let mut expected = Vec::new();
                vm.run(&code, &grid, &env, scalar(0), &mut expected)
                    .unwrap();
                let mut actual = Vec::new();
                fill_grid(&code, &grid, &env, &mut actual).unwrap();
                assert_eq!(actual, expected, "{op:?} {k} {scale}");
            }
        }
    }
}

#[test]
fn rejected_grids_never_append_a_partial_row() {
    let grid = rectangle();
    let mut code = conditional(Arithmetic::Eq, Op::Literal(12, 0));
    let mut out = Vec::new();
    let mut env = [0; real::SLOTS];
    for (k, scale) in [
        (i64::from(i32::MAX), 1.0),
        (1, f64::INFINITY),
        (1, f64::NAN),
    ] {
        env[2] = k;
        env[9] = scale.to_bits() as i64;
        assert_eq!(fill_grid(&code, &grid, &env, &mut out), None);
        assert!(out.is_empty());
    }
    env[9] = 0;
    // The subtraction in the literal arm has no users. A potentially
    // failing replacement must still disqualify the whole kernel.
    let Expr::Choose(test, ..) = code.nodes.last().unwrap().op else {
        unreachable!()
    };
    let dead = code
        .nodes
        .iter()
        .rposition(|node| matches!(node.op, Expr::Binary(Arithmetic::Sub, ..)))
        .unwrap();
    for op in [
        Expr::DivideInt(real::IntegerDivision::Quotient, 1, 0),
        Expr::Check(test, true),
    ] {
        code.nodes[dead].op = op;
        assert_eq!(fill_grid(&code, &grid, &env, &mut out), None);
        assert!(out.is_empty());
    }
}
