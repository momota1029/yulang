use super::*;

fn check(source: &str, expected: usize) {
    let (script, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(source.into(), None)
        .unwrap();
    let mut reference = Vec::new();
    script
        .run_with_host(&mut reference, 65536, Host::Preview)
        .unwrap();
    let mut report = Report::default();
    let answer = execute::<false>(&p.0, 65536, &mut report, None).unwrap();
    assert_eq!(answer, reference, "{source}");
    assert_eq!(report.wide_folds, expected, "{source}");
    for depth in [0, 1, 2, 65536] {
        assert_eq!(
            p.run(depth),
            p.observe(depth).map(|x| x.0),
            "{source} at {depth}"
        );
    }
}

#[test]
fn simultaneous_paths_and_short_circuit_joins() {
    for (n, fast) in [(0, 0), (63, 0), (64, 1), (129, 1)] {
        for row in [
            "(b or c, d, a, c)",
            "(b, c, d, a)",
            "(if b: true else: c, a, false, true)",
            "(a or (d or b), b or c or a, d, c)",
            "(if a: b or c else: c or b, c, d, false)",
            "(a and true, b and false, c or true, d or false)",
        ] {
            check(
                &format!(
                    r"say: ((-7)..<({})).fold (true,false,false,false) \(a,b,c,d) i -> {row}",
                    n - 7
                ),
                fast,
            );
        }
    }
    check(
        r"say: (0..<71).fold (false,false,false,false,false,false,false,true) \(a,b,c,d,e,f,g,h) i ->
    my next = g or h
    (next,a,b,c,d,e,f,g)",
        1,
    );
}

#[test]
fn nonlinear_rows_and_distinct_tuple_exits() {
    for row in [
        "(a and b, a)",
        "(if a: (if b: false else: true) else: b, a)",
        "(if a: false else: true, b)",
        "(not (a == b), a and not b)",
        "(a == b, not a)",
        "(if a: not b else: a, if b: not a else: b)",
        "if a: (not b, a) else: (b, not a)",
        "if a: (if b: (false,false) else: (true,true)) else: (b, not b)",
    ] {
        for seed in ["true,true", "true,false", "false,true", "false,false"] {
            check(
                &format!(r"say: (0..<97).fold ({seed}) \(a,b) i -> {row}"),
                1,
            );
        }
    }
    check(
        r"say: (0..<77).fold (true,false,false,false,false,false,true,true) \(a,b,c,d,e,f,g,h) i -> (h and g,a,b,c,d,e,f,g)",
        1,
    );
    check(
        r"say: (0..<129).fold (true,true,true,true,true,true,true,true) \(a,b,c,d,e,f,g,h) i ->
    if a and b and c and d and e and f and g and h: (false,b,c,d,e,f,g,h)
    else: (a,b,c,d,e,f,g,h)",
        1,
    );
}

#[test]
fn unary_truth_tables_and_multiple_returns() {
    for body in [
        "s",
        "false",
        "true",
        "not s",
        "s == false",
        "if s: false else: true",
        "s and not s",
        "s or not s",
    ] {
        for seed in ["true", "false"] {
            for (len, fast) in [(63, 0), (64, 1), (65, 1)] {
                check(
                    &format!(r"say: (0..<{len}).fold {seed} \s i -> {body}"),
                    fast,
                );
            }
        }
    }
}

#[test]
fn changing_indices_and_calls_keep_the_original_execution() {
    check(r"say: (0..<97).fold (true,true) \(a,b) i -> (i < 3, a)", 0);
    check(
        r"say: (0..<97).fold true \s i -> if s: i == 5 else: true",
        0,
    );
    check(
        r"say: (0..<97).fold (true,false) \(a,b) i -> if a: (not b,a) else: (i == 2, b)",
        0,
    );
    check(
        r"act ask:
    our get: bool -> bool
my one b = catch (ask::get b):
    ask::get x, k -> k x
    v -> v
say: (0..<67).fold (false,true) \(a,b) i -> (a or one b,a)",
        0,
    );
}

#[test]
fn every_two_bit_function_and_every_initial_state() {
    for functions in 0..256 {
        let mut table = Table::default();
        table[0][0] = functions & 15;
        table[1][0] = functions >> 4;
        for seed in 0..4 {
            let mut x = seed;
            for n in 0..=16 {
                assert_eq!(orbit::run(&table, 2, seed, n), x);
                let low = functions >> x & 1;
                let high = functions >> (x + 4) & 1;
                x = (low + high * 2) as u8;
            }
        }
    }
}

#[test]
fn full_byte_period_and_long_transient() {
    for cycle in [false, true] {
        let mut table = Table::default();
        for x in 0..=u8::MAX {
            let y = if cycle {
                x.wrapping_add(1)
            } else {
                x.saturating_add(1)
            };
            for (j, row) in table.iter_mut().enumerate() {
                row[usize::from(x / 64)] |= u64::from((y >> j) & 1) << (x % 64);
            }
        }
        for x in 0..=u8::MAX {
            for n in [
                0,
                1,
                63,
                64,
                128,
                254,
                255,
                256,
                257,
                513,
                1 << 22,
                usize::MAX,
            ] {
                let expected = if cycle {
                    x.wrapping_add(n as u8)
                } else {
                    x.saturating_add(n.min(255) as u8)
                };
                assert_eq!(orbit::run(&table, 8, x, n), expected);
            }
        }
    }
}

#[test]
fn rows_and_squares_match_all_eight_bit_states() {
    for n in 2..=WIDTH {
        for row in 0..1u16 << n {
            let mut output = [0; BLOCKS];
            for (block, word) in output[..blocks(n)].iter_mut().enumerate() {
                for bit in 0..64 {
                    if (64 * block + bit) as u16 & row != 0 {
                        *word |= 1 << bit;
                    }
                }
            }
            assert_eq!(predecessors(&output, n), Some(row));
            output[blocks(n) - 1] ^= 1u64 << 63;
            assert_eq!(predecessors(&output, n), None);
        }
    }
    for seed in 0..TRUE {
        let rows = [
            0b110, 0b1000, 0b10000, 0b1, 0b100000, 0b1000000, 0b10000000, TRUE,
        ];
        let mut x = seed | TRUE;
        for n in 0..=20 {
            let mut result = seed | TRUE;
            Graph { rows, n: 8 }.repeat(&mut result, n).unwrap();
            assert_eq!(result, x);
            let old = x;
            x = TRUE;
            for (i, &row) in rows.iter().enumerate() {
                if (0..=WIDTH).any(|j| (row & (1 << j)) != 0 && (old & (1 << j)) != 0) {
                    x |= 1 << i;
                }
            }
        }
    }
}

#[test]
fn the_carry_chain_reaches_every_assignment() {
    for n in [255, 256, 257] {
        check(
            &format!(
                r"say: (0..<{n}).fold (false,false,false,false,false,false,false,false) \(a,b,c,d,e,f,g,h) i ->
    my ab = a and b
    my abc = ab and c
    my abcd = abc and d
    my abcde = abcd and e
    my abcdef = abcde and f
    (not a,not (b == a),not (c == ab),not (d == abc),not (e == abcd),not (f == abcde),not (g == abcdef),not (h == (abcdef and g)))"
            ),
            1,
        );
    }
}

#[test]
fn a_call_reached_only_in_the_last_block_cancels_the_whole_table() {
    check(
        r"act ask:
    our get: bool -> bool
my one x = catch (ask::get x):
    ask::get b, k -> k (not b)
    v -> v
say: (0..<65).fold (false,false,false,false,false,false,true,true) \(a,b,c,d,e,f,g,h) i ->
    if not (g and h): (a,b,c,d,e,f,g,h)
    else: (one a,b,c,d,e,f,g,h)",
        0,
    );
}
