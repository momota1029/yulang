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
fn singleton_samples_are_not_a_certificate() {
    for row in [
        "(a and b, a)",
        "(if a: (if b: false else: true) else: b, a)",
        "(if a: false else: true, b)",
        "(i < 3, a)",
    ] {
        check(
            &format!(r"say: (0..<97).fold (true,true) \(a,b) i -> {row}"),
            0,
        );
    }
    check(
        r"say: (0..<77).fold (true,false,false,false,false,false,true,true) \(a,b,c,d,e,f,g,h) i -> (h and g,a,b,c,d,e,f,g)",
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
