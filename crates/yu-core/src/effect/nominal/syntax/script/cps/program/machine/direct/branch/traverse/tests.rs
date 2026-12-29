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
