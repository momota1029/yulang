use super::*;
use num_bigint::BigInt;

fn num(n: impl Into<BigInt>) -> Value {
    Value::Num(n.into())
}

fn prepared(code: &Program) -> [Step; 3] {
    let mut steps = [Step::Eval(0), Step::Eval(1), Step::Eval(2)];
    code.group_selections(&mut steps, |i| i == 2);
    steps
}

#[test]
fn immediate_integers_preserve_order_and_exact_results() {
    let original = [Step::Eval(0), Step::Eval(1), Step::Eval(2)];
    for op in [Op::Add, Op::Sub, Op::Mul, Op::Eq, Op::Less, Op::Greater] {
        for first in [false, true] {
            let mask = if first { 1 } else { 2 };
            for k in [i32::MIN, -1, 0, 1, i32::MAX] {
                let code = binary_program(op, num(k), num(k), mask);
                each_storage(code, |p| {
                    let steps = prepared(&p);
                    let Step::Binary(b) = steps[2] else { panic!() };
                    assert!(
                        matches!(b.inputs, Inputs::Integer { cell, literal, literal_first }
                        if cell == u32::from(first) && literal == k && literal_first == first)
                    );
                    assert!(p.replay_assignments(&steps, |i| i == 2).is_some());
                    for v in [
                        num(-7),
                        num(0),
                        num(k),
                        num(i64::MIN),
                        num(i64::MAX),
                        num(BigInt::from(1) << 193usize),
                        num(BigInt::from(-1) << 193usize),
                    ] {
                        let (x, y) = if first { (num(k), v) } else { (v, num(k)) };
                        let cells = [Slot::scalar(x.clone()), Slot::scalar(y.clone())];
                        assert_eq!(b.evaluate(p.image(), &cells), op.apply(x, y));
                    }
                    for reject in [false, true] {
                        assert_eq!(
                            observe_binary(&p, &steps, reject),
                            observe_binary(&p, &original, reject)
                        );
                    }
                });
            }
        }
    }
}

#[test]
fn only_exact_small_literals_in_supported_operations_are_embedded() {
    for x in [
        num(i64::from(i32::MIN) - 1),
        num(i64::from(i32::MAX) + 1),
        num(BigInt::from(1) << 140usize),
    ] {
        for mask in 0..4 {
            let code = binary_program(Op::Add, x.clone(), x.clone(), mask);
            assert!(matches!(
                prepared(&code)[2],
                Step::Binary(Binary {
                    inputs: Inputs::Pair(_),
                    ..
                })
            ));
        }
    }
    for (op, mask) in [(Op::Add, 0), (Op::Sub, 3), (Op::Div, 2), (Op::Div, 1)] {
        let code = binary_program(op, num(7), num(0), mask);
        let steps = prepared(&code);
        assert!(matches!(
            steps[2],
            Step::Binary(Binary {
                inputs: Inputs::Pair(_),
                ..
            })
        ));
        if op == Op::Div {
            assert!(matches!(
                observe_binary(&code, &steps, false).0,
                Some(Exit::Abort(_))
            ));
        }
    }
}

#[test]
fn integer_immediates_defer_on_tags_or_edits_and_replay_checks_both_sides() {
    use super::super::super::{Atom, LiveTag};
    use crate::effect::nominal::Key;
    for mask in [1, 2] {
        let code = binary_program(Op::Sub, num(13), num(-5), mask);
        each_storage(code, |mut p| {
            let mut steps = prepared(&p);
            let Step::Binary(b) = steps[2] else { panic!() };
            let mut cells = [Slot::scalar(num(13)), Slot::scalar(num(-5))];
            assert_eq!(b.evaluate(p.image(), &cells), Some(Exit::Return(num(18))));
            assert!(b.evaluate(p.image(), &[]).is_none());
            let i = usize::from(mask == 1);
            cells[i] = Slot::Atom(Atom {
                tag: Some(LiveTag::new(Key { owner: 2, tag: 5 })),
                value: num(9),
            });
            assert!(b.evaluate(p.image(), &cells).is_none());
            cells[i] = Slot::scalar(Value::Bit(true));
            assert!(b.evaluate(p.image(), &cells).is_none());
            let Step::Binary(ref mut altered) = steps[2] else {
                panic!()
            };
            let Inputs::Integer {
                ref mut literal, ..
            } = altered.inputs
            else {
                panic!()
            };
            *literal += 1;
            assert!(p.replay_assignments(&steps, |_| true).is_none());
            steps[2] = Step::Binary(b);
            let at = p.image().public() + 2;
            p.executable.0.bodies.code_mut(at).unwrap()[1 - i] = I::Push(num(41));
            assert!(p.replay_assignments(&steps, |i| i == 2).is_some());
            assert_eq!(
                observe_binary(&p, &steps, false).1,
                [num(if mask == 1 { 46 } else { -28 })]
            );
            assert!(matches!(
                prepared(&p)[2],
                Step::Binary(Binary {
                    inputs: Inputs::Pair(_),
                    ..
                })
            ));
        });
    }
}
