//! Exact range boundaries and indexed updates of range-backed lists.
use super::*;

#[test]
fn the_final_machine_integer_is_included_only_for_a_closed_range() {
    check(
        r#"my hi = 9223372036854775807
say: ((hi-1)..hi).map: \i -> i
say: ((hi-1)..<hi).map: \i -> i
say: (hi..<(hi+2)).map: \i -> i"#,
        "[9223372036854775806, 9223372036854775807]\n[9223372036854775806]\n\
         [9223372036854775807, 9223372036854775808]\n",
    );
}

#[test]
fn a_wide_lower_bound_can_step_into_machine_integers() {
    check(
        r#"my lo = -9223372036854775808
for i in (lo-1)..lo: say i
say: (lo..<(lo+2)).map: \i -> i
say: (9223372036854775807..lo).map: \i -> i"#,
        "-9223372036854775809\n-9223372036854775808\n\
         [-9223372036854775808, -9223372036854775807]\n[]\n",
    );
}

#[test]
fn display_keeps_the_excluded_bound_when_the_first_item_is_wide() {
    check(
        r#"my r = (9223372036854775807<..)
say r
for i in r:
    say i
    last"#,
        "within (excluded 9223372036854775807, unbounded)\n9223372036854775808\n",
    );
}

#[test]
fn seeding_a_running_total_keeps_the_numeric_loop() {
    let report = check(
        r#"my totals seed =
    my $row = (0..5).map: \i -> i
    my original = $row
    &row[0] = seed
    my initial = $row
    for i in 1..5:
        &row[i] = $row[i-1] + $row[i]
    (original, initial, $row)
say: totals 10"#,
        "([0, 1, 2, 3, 4, 5], [10, 1, 2, 3, 4, 5], [10, 11, 13, 16, 20, 25])\n",
    );
    assert_eq!(report.range_elements, 6);
    assert_eq!(report.local_steps, 5);
}

#[test]
fn writes_to_a_nested_middle_view_detach_only_the_updated_row() {
    check(
        r#"my xs:list int = [..(-2..<5)]
my middle = case xs:
    [_,..ys,_] -> ys
    _ -> []
my $rows = [middle,middle]
&rows[0][1] = 42
my saved = $rows[0]
&rows[0][2] = 9223372036854775808
say xs
say saved
say $rows"#,
        "[-2, -1, 0, 1, 2, 3, 4]\n[-1, 42, 1, 2, 3]\n\
         [[-1, 42, 9223372036854775808, 2, 3], [-1, 0, 1, 2, 3]]\n",
    );
}

#[test]
fn a_small_store_preserves_a_range_with_a_wide_last_element() {
    check(
        r#"my $xs:list int = [..(9223372036854775806..9223372036854775808)]
&xs[0] = 1
say $xs"#,
        "[1, 9223372036854775807, 9223372036854775808]\n",
    );
}

#[test]
fn an_indexed_store_uses_the_range_selected_by_its_rhs() {
    check(
        r#"my $xs:list int = [..(1..3)]
my change () =
    say "once"
    &xs = [..(10..13)]
    7
&xs[1] = change()
say $xs"#,
        "once\n[10, 7, 12, 13]\n",
    );
}

#[test]
fn each_resumption_gets_its_own_range_update() {
    let report = check(
        r#"act pick:
    our get: () -> int
my choose(x: [pick] _) = catch x:
    pick::get(), k -> k 3 + k 8
    v -> v
my run () =
    my $xs:list int = [..(5..7)]
    &xs[1] = pick::get()
    &xs[0] = $xs[0] + $xs[1]
    $xs
say: choose: run ()"#,
        "[8, 3, 7, 13, 8, 7]\n",
    );
    assert_eq!(report.resumes, 2);
}

#[test]
fn resizing_columns_preserves_uniforms_and_the_order_of_subtraction() {
    for n in [1, 15, 16, 17, 85, 86, 255, 256, 257, 513] {
        let sum = (1..=n as i64).fold(7, |s, x| 10 - (x * 3 + 1) - s);
        let report = check(
            &format!("say: (1..{n}).fold 7: \\s x -> 10-(x*3+1)-s"),
            &format!("{sum}\n"),
        );
        assert_eq!(report.batch_elements, n);
    }
}

#[test]
fn overflow_discards_the_unfinished_short_block() {
    let report = check(
        r#"my base = 9223372036854775805
say: (0..<4).map: \i -> base+i
say: (1..3).fold base: \s i -> s+i"#,
        "[9223372036854775805, 9223372036854775806, 9223372036854775807, 9223372036854775808]\n\
         9223372036854775811\n",
    );
    assert_eq!((report.batch_elements, report.batch_fallbacks), (0, 2));
}

#[test]
fn a_narrow_final_block_overflows_after_the_committed_prefix() {
    // The result is MAX at index 256. The next row overflows, so only
    // the first 256 rows may be committed by the batch evaluator.
    let report = check(
        r#"my base = 9223372036854775295
my xs = (0..<258).map: \i -> base + i*2
say: (xs[0], xs[255], xs[256], xs[257])"#,
        "(9223372036854775295, 9223372036854775805, 9223372036854775807, 9223372036854775809)\n",
    );
    assert_eq!((report.batch_elements, report.batch_fallbacks), (256, 1));
}
