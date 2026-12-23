use super::*;
use real::{Guarded, Op, Plan};

fn map(src: u8, ops: Vec<Op>, item: Kind, input: &[i64]) -> Option<Vec<i64>> {
    let plan = Guarded {
        code: Plan {
            ops: ops.into_boxed_slice(),
            outputs: Box::new([src]),
            tuple: false,
        },
        inputs: Box::new([]),
    };
    let kernel = Kernel::lower(&plan, &[Word::Unit; real::SLOTS], None, item, None).unwrap();
    let grid = Grid {
        rows: Axis::Range(0),
        cols: Axis::Values(Cow::Borrowed(input)),
        height: 1,
        width: input.len(),
    };
    let executable = Executable::new(&kernel, [false, true]).unwrap();
    let mut output = vec![111, 222];
    let result = executable.run(&grid, &[0; real::SLOTS], 0, &mut output);
    assert_eq!(&output[..2], &[111, 222]);
    let mut portable = vec![];
    let reference =
        portable::Workspace::default().run(&kernel, &grid, &[0; real::SLOTS], 0, &mut portable);
    assert_eq!(reference, result);
    result?;
    assert_eq!(portable, &output[2..]);
    Some(portable)
}

#[test]
fn signed_zero_and_canonical_nan_survive_native_arithmetic() {
    let bits = |x: f64| x.to_bits() as i64;
    let spellings = [
        bits(-0.0),
        bits(0.0),
        bits(f64::INFINITY),
        bits(f64::from_bits(0xfff8_1234_5678_9abc)),
    ];
    let ops = vec![
        Op::Literal(1, (-1.0f64).to_bits()),
        Op::Binary(2, Arithmetic::Mul, 0, 1),
    ];
    assert_eq!(
        map(2, ops, Kind::Real, &spellings).unwrap(),
        [
            bits(0.0),
            bits(-0.0),
            bits(f64::NEG_INFINITY),
            bits(f64::NAN)
        ]
    );
}

#[test]
fn only_exact_conversions_enter_the_machine_loop() {
    let cast = |xs: &[i64]| map(1, vec![Op::Cast(1, 0, Base::Float)], Kind::Int, xs);
    let edge = 1i64 << 53;
    let xs = [-edge, -1, 0, edge];
    assert_eq!(cast(&xs).unwrap(), xs.map(|x| (x as f64).to_bits() as i64));
    for v in [i64::MIN, -edge - 1, edge + 1, i64::MAX] {
        assert!(cast(&[2, 3, v, 4]).is_none());
    }
}
