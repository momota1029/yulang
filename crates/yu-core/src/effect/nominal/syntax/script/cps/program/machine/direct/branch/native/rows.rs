use super::*;

fn recursive(b: &Body, x: i64, stop: i64) -> Option<i64> {
    if (b.first < 0 && x <= stop) || (b.first > 0 && x >= stop) {
        return Some(b.leaf.unwrap_or(x));
    }
    let a = recursive(b, x + b.first, stop)?;
    let c = recursive(b, x + b.second, stop)?;
    match b.op {
        Arithmetic::Add => a.checked_add(c),
        Arithmetic::Sub => a.checked_sub(c),
        Arithmetic::Mul => a.checked_mul(c),
        _ => unreachable!(),
    }
}

#[test]
fn increasing_and_decreasing_paths_preserve_overshoot_and_operand_order() {
    for dir in [-1i64, 1] {
        let (cmp, stop) = if dir < 0 {
            (Arithmetic::Less, -4)
        } else {
            (Arithmetic::Greater, -2)
        };
        for first in 1..=5 {
            for second in 1..=5 {
                for op in [Arithmetic::Add, Arithmetic::Sub, Arithmetic::Mul] {
                    for leaf in [None, Some(1), Some(-2)] {
                        let b = Body {
                            first: first * dir,
                            second: second * dir,
                            op,
                            leaf,
                            cost: 1,
                            ret: 0,
                        };
                        for gap in 1..=11 {
                            let arg = stop - dir * gap;
                            let height = (gap as usize).div_ceil(first.min(second) as usize);
                            assert_eq!(
                                b.run(arg, cmp, false, -3, height),
                                recursive(&b, arg, stop),
                                "{arg} {dir} {first} {second}"
                            );
                            assert_eq!(b.run(arg, cmp, false, -3, height - 1), None);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn the_range_check_applies_to_each_join_and_each_depth_charge() {
    let mut b = Body {
        first: -1,
        second: -2,
        op: Arithmetic::Add,
        leaf: None,
        cost: 1,
        ret: 0,
    };
    assert_eq!(
        b.run(92, Arithmetic::Less, false, 2, 91),
        Some(7_540_113_804_746_346_429)
    );
    assert_eq!(b.run(93, Arithmetic::Less, false, 2, 92), None);
    assert_eq!(b.run(92, Arithmetic::Less, false, 2, 90), None);
    b.op = Arithmetic::Sub;
    b.first = -2;
    assert_eq!(b.run(256, Arithmetic::Eq, false, 0, 128), Some(0));
    assert_eq!(b.run(258, Arithmetic::Eq, false, 0, 129), None);
    assert_eq!(b.run(255, Arithmetic::Eq, false, 0, 128), None);
    b.second = 1;
    assert_eq!(b.run(4, Arithmetic::Less, false, 2, 128), None);
}

#[test]
fn shifts_near_signed_limits_are_not_truncated_to_machine_indices() {
    let b = Body {
        first: i64::from(i32::MIN),
        second: -1,
        op: Arithmetic::Sub,
        leaf: None,
        cost: 1,
        ret: 0,
    };
    let stop = i64::from(i32::MIN) - 1;
    for gap in 1..=20 {
        let arg = stop + gap;
        assert_eq!(
            b.run(arg, Arithmetic::Less, false, i32::MIN, 20),
            recursive(&b, arg, stop)
        );
    }
}

#[test]
fn retry_large_joins_without_relaxing_depth_or_unbounded_products() {
    let mut b = Body {
        first: -1,
        second: -2,
        op: Arithmetic::Add,
        leaf: None,
        cost: 3,
        ret: 0,
    };
    assert_eq!(
        b.wide(93, Arithmetic::Less, false, 2, 3 * 92),
        Some(BigInt::from(12_200_160_415_121_876_738u64))
    );
    assert_eq!(b.wide(93, Arithmetic::Less, false, 2, 3 * 92 - 1), None);
    b.op = Arithmetic::Mul;
    b.second = -1;
    b.leaf = Some(-2);
    assert_eq!(
        b.wide(11, Arithmetic::Eq, false, 0, 33),
        Some(BigInt::from(1) << 2048)
    );
    assert_eq!(b.wide(12, Arithmetic::Eq, false, 0, 36), None);
    b.first = 3;
    b.second = 2;
    b.leaf = Some(1);
    b.op = Arithmetic::Add;
    // Start with the three leaves at 3, 2 and 1. The input 0 still branches.
    let mut values = vec![BigInt::from(1); 3];
    for _ in (-218..=0).rev() {
        let k = values.len();
        values.push(&values[k - 2] + &values[k - 3]);
    }
    assert_eq!(
        b.wide(-218, Arithmetic::Greater, false, 0, 330),
        values.pop()
    );
}
