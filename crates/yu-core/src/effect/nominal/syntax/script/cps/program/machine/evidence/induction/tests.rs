use super::*;

#[test]
fn first_hit_agrees_with_bounded_enumeration() {
    for start in -6..=6 {
        for step in -3..=3 {
            let p = Progression { start, step };
            for bound in -6..=6 {
                for op in [Arithmetic::Eq, Arithmetic::Less, Arithmetic::Greater] {
                    let expected = (0..=14).find(|&n| {
                        let x = p.at(n).unwrap();
                        match op {
                            Arithmetic::Eq => x == bound,
                            Arithmetic::Less => x < bound,
                            _ => x > bound,
                        }
                    });
                    assert_eq!(p.first(op, bound), expected);
                }
            }
        }
    }
    assert_eq!(
        Progression {
            start: i64::MAX - 1,
            step: 2
        }
        .first(Arithmetic::Greater, i64::MAX - 1),
        None
    );
    assert_eq!(
        Progression {
            start: i64::MIN + 1,
            step: -2
        }
        .first(Arithmetic::Less, i64::MIN + 1),
        None
    );
}

fn check(src: &str, answer: &str, operations: usize) {
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let mut report = Report::default();
    let actual = execute::<false>(&p.0, 128, &mut report, None).unwrap();
    assert_eq!(actual, answer.as_bytes());
    for depth in [0, 1, 2, 3, 128] {
        assert_eq!(p.run(depth), p.observe(depth).map(|v| v.0));
    }
    assert_eq!(report.grouped_steps, operations, "{src}");
}

const STATE: &str = r#"act st:
    our get: () -> int
    our put: int -> ()
my state(x: [st] _, s) = catch x:
    st::get(), k -> state(k s, s)
    st::put v, k -> state(k (), v)
    v -> v+s
my go () =
    my i = st::get()
    if i == 0: i
    else:
        st::put(i-2)
        go()
say: state(go(), 18)"#;

#[test]
fn the_last_read_returns_through_the_current_handler() {
    check(STATE, "0\n", 19);
    check(&STATE.replace("i == 0", "i < 5"), "8\n", 15);
    check(
        &STATE.replace("i == 0", "i > 25").replace("i-2", "i+4"),
        "52\n",
        5,
    );
    check(&STATE.replace("i == 0", "i < 20"), "36\n", 1);
}

const TICK: &str = r#"act step:
    our next: () -> int
my run (action: [step] _) s = catch action:
    step::next(), k -> run (k s) (s+1)
    v -> v+s
my loop n =
    my x = step::next()
    if n == 0: x
    else: loop(n-1)
say: run (loop 10) 2"#;

#[test]
fn the_read_itself_can_advance_an_independent_counter() {
    check(TICK, "25\n", 11);
    check(&TICK.replace("s+1", "s-2"), "-38\n", 11);
    check(
        &TICK.replace("n == 0", "n < 3").replace("n-1", "n-3"),
        "11\n",
        4,
    );
    check(
        &TICK.replace("10) 2", "10) 9223372036854775806"),
        "18446744073709551633\n",
        0,
    );
}

#[test]
fn a_second_effect_or_modified_reply_keeps_the_original_execution() {
    check(
        &STATE
            .replace("k s, s", "k (s+1), s")
            .replace("i-2", "i-3")
            .replace("i == 0", "i < 2"),
        "1\n",
        0,
    );
    check(
        &STATE.replace("st::put(i-2)", "st::put(i-2)\n        st::put(i-2)"),
        "0\n",
        0,
    );
}
