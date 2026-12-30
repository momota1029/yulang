use super::super::{Arithmetic, Op, SLOTS};
use super::*;
use smallvec::smallvec;

#[test]
fn runs_and_cycles_agree_at_each_break_and_the_end_of_the_slice() {
    let xs: Vec<i64> = (0..1024).map(|x| 10 * x - 7).collect();
    for op in [IntegerDivision::Quotient, IntegerDivision::Remainder] {
        for d in [1, 2, 3, 7, 8, 132, 256, 511, 512, 701] {
            for lo in [0, 1, 2, d - 1, d, d + 1, 299] {
                for n in [1, 2, 129, 255, 256, 257, 500] {
                    let positions: Vec<usize> = (0..n)
                        .map(|i| op.checked(i as i64 + lo, d).unwrap() as usize)
                        .collect();
                    let size = positions.iter().max().unwrap() + 1;
                    if size <= xs.len() {
                        let expected = positions.iter().map(|&i| xs[i]).collect::<Vec<_>>();
                        assert_eq!(
                            divided(op, d, lo, n, &xs[..size]),
                            Some((positions[0], expected))
                        );
                        assert_eq!(divided(op, d, lo, n, &xs[..size - 1]), None);
                    } else {
                        assert_eq!(divided(op, d, lo, n, &xs), None);
                    }
                }
            }
        }
        assert!(divided(op, 0, 0, 128, &xs).is_none());
        assert!(divided(op, 5, i64::MAX - 60, 128, &xs).is_none());
        if usize::BITS >= 64 {
            assert!(
                divided(op, i64::MAX, i64::MAX - 127, 128, &xs).is_some()
                    == (op == IntegerDivision::Quotient)
            );
        }
    }
}

fn address(op: Arithmetic, amount: i64) -> Box<Expression> {
    let mut slots = [0; SLOTS];
    slots[1] = amount;
    Box::new(Expression {
        slots,
        item: 0,
        index: 2,
        steps: smallvec![Op::Binary(2, op, 0, 1)],
    })
}

#[test]
fn keys_cover_operand_order_origin_length_and_captures_and_never_retain_data() {
    let mut index = Positions::default();
    let mut scratch = portable::Workspace::default();
    let xs: Vec<i64> = (0..1024).map(|x| x * x).collect();
    let mut read = |index: &mut Positions, op, c, lo, n, values: &[i64]| {
        index.read(&mut scratch, address(op, c), 0, lo, n, values)
    };
    use Arithmetic::{Add, Sub};
    assert_eq!(
        read(&mut index, Add, 3, 0, 512, &xs).unwrap().1,
        &xs[3..515]
    );
    assert_eq!(index.used, 0);
    assert_eq!(
        read(&mut index, Add, 3, 0, 512, &xs).unwrap().1,
        &xs[3..515]
    );
    assert_eq!(index.used, 512);
    assert_eq!(
        read(&mut index, Add, 3, 0, 512, &xs[5..]).unwrap().1,
        &xs[8..520]
    );
    assert!(read(&mut index, Add, 3, 0, 512, &xs[..514]).is_none());
    assert_eq!(
        read(&mut index, Add, 3, 0, 511, &xs).unwrap().1,
        &xs[3..514]
    );
    assert_eq!(index.used, 0);
    for (op, c, lo, start) in [
        (Add, 3, 1, 4),
        (Add, 2, 1, 3),
        (Sub, -2, 1, 3),
        (Sub, -1, 1, 2),
    ] {
        for used in [0, 511, 511] {
            assert_eq!(
                read(&mut index, op, c, lo, 511, &xs).unwrap().1,
                &xs[start..start + 511]
            );
            assert_eq!(index.used, used);
        }
    }
    assert!(read(&mut index, Add, i64::MAX - 1, 1, 511, &xs).is_none());
    assert_eq!(index.used, 0);
    assert!(read(&mut index, Sub, 10, 1, 511, &xs).is_none());
}

#[test]
fn index_storage_is_bounded_for_many_inputs_and_shorter_replacements() {
    let mut index = Positions::default();
    let mut scratch = portable::Workspace::default();
    let xs = vec![7; WORDS + 1];
    for n in [WORDS + 1, WORDS, WORDS / 8, 256] {
        for column in 0..inputs::LIMIT {
            for _ in 0..3 {
                let (i, v) = index
                    .read(&mut scratch, address(Arithmetic::Add, 0), column, 0, n, &xs)
                    .unwrap();
                assert_eq!(i, 0);
                assert_eq!(v, &xs[..n]);
                assert!(index.used <= WORDS);
                assert_eq!(
                    index.used,
                    index
                        .last
                        .iter()
                        .flatten()
                        .map(|r| r.indices.len())
                        .sum::<usize>()
                );
            }
        }
    }
}
