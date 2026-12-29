use super::*;

fn check(source: &str, expected: &str, items: usize) {
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(source.into(), None)
        .unwrap();
    let mut report = Report::default();
    let bytes = execute::<false>(&program.0, 65536, &mut report, None).unwrap();
    assert_eq!(bytes, expected.as_bytes());
    assert_eq!(program.observe(65536).unwrap().0, bytes);
    assert_eq!(report.grouped_steps, items);
}

const CALL: &str = r#"my value n = if n < 2: n else: value(n-1) + value(n-2)
my xs = (0..<143).map: \i -> std::int::mod(i*i*23+i*7,13)
"#;

#[test]
fn direct_and_indexed_calls_preserve_both_operand_orders_and_offsets() {
    check(
        &format!(
            r#"{CALL}my total (ys:list int) =
    (5..<141).fold (-3): \s i -> s + value ys[i]
say: total xs
say: (5..<141).fold 33: \s i -> s + value xs[i]
say: xs.fold 27: \s n -> s - value n
say: xs.fold 27: \s n -> value n - s"#
        ),
        "3710\n3746\n-3713\n-25\n",
        2 * (136 + 143),
    );
}

#[test]
fn collisions_in_a_map_check_the_full_argument_and_keep_leaf_signs() {
    check(
        r#"my both n = if n < 2: n else: both(n-1) + both(n-2)
my ns = (0..<139).map: \i -> if i < 10: 5 else: -59
my xs = ns.map both
say (xs[0], xs[9], xs[10], xs[138])"#,
        "(5, 5, -59, -59)\n",
        139,
    );
}

#[test]
fn an_overflowing_fold_restarts_with_the_initial_seed() {
    check(
        &format!(r#"{CALL}say: xs.fold 9223372036854775800: \s n -> s + value n"#),
        "9223372036854779540\n",
        0,
    );
}

#[test]
#[cfg(all(feature = "jit", target_pointer_width = "64"))]
fn closed_tail_arguments_preserve_constant_slots_and_repeated_inputs() {
    let sum = (0i64..1031).map(|i| 4 + 7 * i).sum::<i64>();
    check(
        r#"my more(n:int,a:int,b:int):int =
    if n == 0: a
    else: more(n-1,a+b,b)
my step n = more(n,4,7)
say: (0..<1031).fold 3: \s i -> s + step i"#,
        &format!("{}\n", 3 + sum),
        1031,
    );
}

#[test]
#[cfg(all(feature = "jit", target_pointer_width = "64"))]
fn failed_inner_arithmetic_abandons_the_private_arguments() {
    check(
        r#"my twice(n:int,a:int):int =
    if n == 0: a
    else: twice(n-1,a+a)
my cost n = twice(n,3)
my xs = (0..<1031).map: \i -> if i < 1029: 1 else: 63
say: xs.fold 1: \s n -> s + cost n"#,
        &format!("{}\n", 1 + 6 * 1029 + (6i128 << 63)),
        0,
    );
}

#[test]
fn empty_slots_never_alias_a_real_argument() {
    let mut calls = 0;
    {
        let mut memo = Answers::new(|x: i64| {
            calls += 1;
            Some(x ^ 7)
        });
        for x in [0i64, 1, 64, -64, i64::MIN, i64::MAX, -1, 0] {
            assert_eq!(memo.get(x), Some(x ^ 7));
            assert_eq!(memo.get(x), Some(x ^ 7));
        }
    }
    assert_eq!(calls, 8);
}

#[test]
fn the_selected_interval_can_cross_the_ends_of_a_deque() {
    let mut xs = std::collections::VecDeque::with_capacity(16);
    for i in 0..16 {
        xs.push_back(V::Small(i));
    }
    for _ in 0..5 {
        let v = xs.pop_front().unwrap();
        xs.push_back(v);
    }
    let source = Source::Flat(&xs, 3);
    let mut got = Vec::new();
    visit(&source, 4, 6, |x| {
        got.push(x);
        Some(())
    })
    .unwrap();
    assert_eq!(got, [12, 13, 14, 15, 0, 1]);
    xs[10] = V::Unit;
    assert_eq!(visit(&Source::Flat(&xs, 3), 4, 6, |_| Some(())), None);
    assert_eq!(
        visit(&Source::Range(i64::MAX - 1), 0, 3, |_| Some(())),
        None
    );
    assert_eq!(
        visit(&Source::Range(i64::MAX - 1), 0, 2, |_| Some(())),
        Some(())
    );
}
