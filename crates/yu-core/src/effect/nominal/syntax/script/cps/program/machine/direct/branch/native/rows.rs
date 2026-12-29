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
    assert_eq!(b.run(258, Arithmetic::Eq, false, 0, 129), Some(0));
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

#[test]
fn a_wrapped_slot_retains_both_children_until_the_join() {
    // Independent full table, including the arguments that overshoot
    // the stop. Try both directions and non-commuting subtractions.
    for dir in [1i64, -1] {
        for (d, e) in [
            (1i64, 1i64),
            (1, 2),
            (2, 3),
            (5, 3),
            (3, 12),
            (15, 9),
            (7, 7000),
        ] {
            let cmp = if dir < 0 {
                Arithmetic::Less
            } else {
                Arithmetic::Greater
            };
            let stop = -11i64 + dir;
            for n in [129, 137, 258] {
                let gap = (n - 1) * d.min(e) + 1;
                let b = Body {
                    first: dir * d,
                    second: dir * e,
                    op: Arithmetic::Sub,
                    leaf: None,
                    cost: 2,
                    ret: 0,
                };
                let mut full = vec![BigInt::from(stop)];
                for k in 1..=gap {
                    let child = |s: i64| {
                        if s >= k {
                            BigInt::from(stop + dir * (s - k))
                        } else {
                            full[(k - s) as usize].clone()
                        }
                    };
                    full.push(child(d) - child(e));
                }
                let x = stop - dir * gap;
                let budget = 2 * n as usize;
                assert_eq!(
                    b.wide(x, cmp, false, -11, budget),
                    full.pop(),
                    "{dir} {d} {e} {n}"
                );
                assert_eq!(b.wide(x, cmp, false, -11, budget - 1), None);
            }
        }
    }
}

#[test]
fn exact_growth_and_memory_limits_are_independent_of_the_call_budget() {
    let mut b = Body {
        first: -2,
        second: -2,
        op: Arithmetic::Add,
        leaf: Some(-1),
        cost: 1,
        ret: 0,
    };
    let run = |b: &Body, n| b.wide(n, Arithmetic::Eq, false, 0, usize::MAX);
    assert_eq!(run(&b, 10_000), Some(-(BigInt::from(1) << 5000usize)));
    assert_eq!(run(&b, 10_001), None);
    assert_eq!(run(&b, 131_074), None);
    assert_eq!(run(&b, i64::MAX - 1), None);
    b.op = Arithmetic::Mul;
    b.leaf = Some(-2);
    assert_eq!(run(&b, 260), None);
    b.leaf = Some(-1);
    assert_eq!(run(&b, 260), Some(BigInt::from(1)));
    b.op = Arithmetic::Sub;
    b.second = -8193;
    assert_eq!(b.run(16_548, Arithmetic::Less, false, 1, usize::MAX), None);
    b.second = i64::from(i32::MIN);
    assert_eq!(
        b.run(16_548, Arithmetic::Less, false, 1, usize::MAX),
        Some(8273)
    );
}

#[test]
fn powers_keep_the_same_leaves_for_both_directions_and_signs() {
    // Use all integral arguments, without normalizing the shifts.
    for (a, b) in [
        (1, 1),
        (1, 2),
        (2, 1),
        (4, 6),
        (9, 15),
        (8, 3),
        (7, 8),
        (2, 9),
    ] {
        for dir in [-1i64, 1] {
            let (cmp, bound) = if dir < 0 {
                (Arithmetic::Less, 6)
            } else {
                (Arithmetic::Greater, 4)
            };
            let end = 5i64;
            let n = 5609i64;
            for op in [Arithmetic::Add, Arithmetic::Sub] {
                for leaf in [Some(-3i64), None] {
                    let body = Body {
                        leaf,
                        first: dir * a,
                        second: dir * b,
                        op,
                        cost: 2,
                        ret: 0,
                    };
                    let mut vals = Vec::<BigInt>::new();
                    for i in 1..=n {
                        let read = |d: i64| {
                            if i <= d {
                                BigInt::from(leaf.unwrap_or(end + dir * (d - i)))
                            } else {
                                vals[(i - d - 1) as usize].clone()
                            }
                        };
                        vals.push(if op == Arithmetic::Add {
                            read(a) + read(b)
                        } else {
                            read(a) - read(b)
                        });
                    }
                    let budget = 2 * (n as usize).div_ceil(a.min(b) as usize);
                    let arg = end - dir * n;
                    assert_eq!(body.wide(arg, cmp, false, bound, budget), vals.pop());
                    assert_eq!(body.wide(arg, cmp, false, bound, budget - 1), None);
                }
            }
        }
    }
}

#[test]
fn shifting_the_initial_block_agrees_at_every_early_power_boundary() {
    for a in 1..=power::MAX_ORDER {
        for b in 1..=power::MAX_ORDER {
            let d = a.max(b);
            for sub in [false, true] {
                let start = |i: usize| 13 - 7 * i as i64;
                let mut xs: Vec<BigInt> = (0..d).map(|i| BigInt::from(start(i))).collect();
                for i in d..=257 {
                    xs.push(if sub {
                        &xs[i - a] - &xs[i - b]
                    } else {
                        &xs[i - a] + &xs[i - b]
                    });
                    if i <= 12
                        || i.is_power_of_two()
                        || (i + 1).is_power_of_two()
                        || (i - 1).is_power_of_two()
                    {
                        assert_eq!(power::at(a, b, sub, i, start), xs[i]);
                    }
                }
            }
        }
    }
}

#[test]
fn signed_quadratic_shifts_accept_non_unit_and_zero_seeds() {
    let n = 8203;
    for (a, b) in [(1, 1), (1, 2), (2, 1)] {
        let d = a.max(b);
        for sub in [false, true] {
            for seed in [[0i64, 0], [1, 0], [-1, 1], [0, -11], [i64::MIN, i64::MAX]] {
                let mut prev = BigInt::from(seed[0]);
                let mut last = BigInt::from(seed[d - 1]);
                for i in d..=n {
                    let mut y = if a == 1 { last.clone() } else { prev.clone() };
                    let rhs = if b == 1 { &last } else { &prev };
                    if sub {
                        y -= rhs;
                    } else {
                        y += rhs;
                    }
                    prev = last;
                    last = y;
                    if matches!(i, 1023 | 1024 | 1025 | 4095 | 4096 | 8203) {
                        assert_eq!(power::at(a, b, sub, i, |j| seed[j]), last);
                    }
                }
            }
        }
    }
}

#[test]
fn prefix_and_period_match_unreduced_steps_on_both_sides_of_word_boundaries() {
    for [x, y] in [
        [0i64, 0],
        [-7, 12],
        [1, -3],
        [i64::MIN, i64::MAX],
        [0, i64::MIN],
        [i64::MIN, 0],
    ] {
        let seed = [x, y];
        for (a, b, sub) in [(1, 2, false), (2, 1, false), (1, 2, true), (2, 1, true)] {
            let (mut prev, mut last) = (BigInt::from(x), BigInt::from(y));
            for n in 2..=3100 {
                let next = if !sub {
                    &last + &prev
                } else if a == 1 {
                    &last - &prev
                } else {
                    &prev - &last
                };
                prev = last;
                last = next;
                if n < 201
                    || matches!(n, 375..=377|511..=513|751..=753|1023..=1025|1503..=1505|3007..=3009)
                {
                    assert_eq!(power::at(a, b, sub, n, |i| seed[i]), last);
                }
            }
        }
    }
}

#[test]
fn periodic_shortcut_accounts_for_both_signs_of_every_intermediate() {
    use super::term::Term;
    for n in 512..524 {
        let read = |seed: [i64; 2]| i64::long(Arithmetic::Sub, 1, 2, n, |i| seed[i]);
        assert_eq!(read([-7, 12]), Some([-7, 12, 19, 7, -12, -19][n % 6]));
        for seed in [[i64::MIN, 0], [0, i64::MIN], [i64::MAX, -1], [-1, i64::MAX]] {
            assert_eq!(read(seed), None);
        }
        assert_eq!(i64::long(Arithmetic::Sub, 2, 1, n, |_| 1), None);
        assert_eq!(i64::long(Arithmetic::Add, 1, 2, n, |_| 1), None);
    }
}
