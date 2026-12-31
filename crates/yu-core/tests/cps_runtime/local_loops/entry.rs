//! Entry selection can reuse code, never the preceding run's inputs.
use super::*;

#[test]
fn shorter_ranges_and_an_earlier_stop_do_not_reuse_array_addresses() {
    let src = r#"my step xs n limit start =
    my $xs = xs
    my $sum = start
    for i in 0..<n:
        if i == limit: last
        &xs[i] = $xs[i]+i+1
        &sum += $xs[i]
    ($sum,$xs[0],xs[0])
say: step [10,20,30,40] 1024 3 7
say: step [8,7] 2 1 0
say: step [3] 0 0 9
say: step [2] 1 7 6
say: step [4,5,6] 200 0 1"#;
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let expected = b"(73, 11, 10)\n(9, 9, 8)\n(9, 3, 3)\n(9, 3, 2)\n(1, 4, 4)\n";
    check(src, std::str::from_utf8(expected).unwrap());
    for _ in 0..3 {
        assert_eq!(p.run(65536).unwrap(), expected);
        assert_eq!(p.observe(65536).unwrap().0, expected);
    }
}

#[test]
fn identities_preserve_checked_producers_on_rollback() {
    let src = r#"act ask:
    our get: () -> int
my fixed (x:[ask] _) = catch x:
    ask::get (), k -> fixed (k 0)
    y -> y
my run start =
    my $n = start
    for i in 0..<65:
        &n = 1*(0+($n+1-0))*1 + ask::get ()
    $n
say: fixed (run 9223372036854775800)
say: fixed (run 9)"#;
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    for _ in 0..2 {
        let (answer, r) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(answer, b"9223372036854775865\n74\n");
        assert_eq!(answer, p.observe(65536).unwrap().0);
        assert_eq!((r.ssa_rollbacks, r.ssa_steps), (1, 65));
    }
}

#[test]
fn repeated_sites_keep_distinct_updates_after_program_cache_eviction() {
    use std::fmt::Write;
    let mut src = String::new();
    for k in 0..12 {
        writeln!(
            src,
            r#"my add{k} (x:int) =
    my $xs = (0..<1024).map \_ -> (1-1)
    &xs[0] = x
    my saved = $xs
    my $s = {k}
    for i in 0..<8:
        &xs[i] = $xs[i]+i
        &s += $xs[i]
    $s+saved[0]"#
        )
        .unwrap();
    }
    src.push_str("my $total = 0\nfor j in 0..<4:\n");
    for k in 0..12 {
        writeln!(src, "    &total += add{k} j").unwrap();
    }
    src.push_str("say $total");
    // Each of 48 calls sums 0..7, its own site constant, and the seed twice.
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    for _ in 0..2 {
        let (out, r) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(out, b"1752\n");
        assert_eq!(r.local_steps, 48 * 8);
        assert_eq!(out, p.observe(65536).unwrap().0);
    }
}
