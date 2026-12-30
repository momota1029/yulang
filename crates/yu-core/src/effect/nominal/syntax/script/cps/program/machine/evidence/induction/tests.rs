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

#[cfg(not(target_arch = "wasm32"))]
#[test]
fn keep_the_outer_grant_and_return_through_the_inner_guards() {
    use crate::effect::nominal::syntax::script::RunTarget;
    for (program, answer, expected) in [
        (STATE.to_owned(), "0\n", 19),
        (STATE.replace("i == 0", "i < 5"), "8\n", 15),
        (TICK.to_owned(), "25\n", 11),
        (TICK.replace("s+1", "s-2"), "-38\n", 11),
        (
            STATE
                .replace("k s, s", "k (s+2), s")
                .replace("i-2", "i-4")
                .replace("i == 0", "i < 3"),
            "2\n",
            0,
        ),
    ] {
        // The surrounding clock capability narrows the permissions of
        // the suspended action. No time value enters the assertions.
        let source = format!("{program}\nmy stamp = std::time::clock::now()\nsay 7\n");
        Prelude::standard()
            .unwrap()
            .run_selected(source.into(), None, false, true, |target| {
                let RunTarget::Registers(p) = target else {
                    panic!("expected register code")
                };
                let mut report = Report::default();
                let mut out = vec![];
                let mut invocation = terminal::Invocation::new(&mut out, Host::Native, &[]);
                execute::<false>(&p.0, 128, &mut report, Some(&mut invocation)).unwrap();
                assert_eq!(out, format!("{answer}7\n").as_bytes());
                assert_eq!(report.grouped_steps, expected, "{program}");
                let mut traced = vec![];
                let mut invocation = terminal::Invocation::new(&mut traced, Host::Native, &[]);
                execute::<true>(&p.0, 128, &mut Report::default(), Some(&mut invocation)).unwrap();
                assert_eq!(traced, out);
                Ok(Vec::new())
            })
            .unwrap();
    }
}

#[test]
fn an_integer_producer_can_feed_a_single_resuming_handler() {
    let src = r#"act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n: out::give (i*3-10)
my total(x: [out] _, s:int) = catch x:
    out::give v, k -> total(k (), std::int::mod (s+v*v) 1000003)
    _ -> s
say: total (numbers 512) 7"#;
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let mut report = Report::default();
    let result = execute::<false>(&p.0, 1024, &mut report, None).unwrap();
    let sum = (0..512i64).fold(7, |s, i| (s + (i * 3 - 10).pow(2)) % 1000003);
    assert_eq!(result, format!("{sum}\n").as_bytes());
    assert_eq!(p.observe(1024).unwrap().0, result);
    assert_eq!(report.grouped_steps, 512);
}
