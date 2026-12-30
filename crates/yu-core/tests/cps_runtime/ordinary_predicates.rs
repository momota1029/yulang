//! Keep the ordinary interpreter on the path with local state and effects.
use super::*;

#[test]
fn short_circuits_keep_the_compared_bit_and_skip_invalid_indices() {
    check(
        r#"my inspect i =
    my $xs = [4, 7]
    my n = builtin::length $xs
    my hit = i > 0-1 and (i < n and $xs[i] == 7)
    my skip = i < 0 or (i == n or $xs[i] == 4)
    (hit, skip, not hit)
say: inspect: 0-1
say: inspect 0
say: inspect 1
say: inspect 2"#,
        "(false, true, true)\n(false, true, true)\n(true, false, false)\n(false, true, true)\n",
    );
}

#[test]
fn the_next_branch_can_test_an_earlier_comparison() {
    check(
        r#"my run n =
    my $x = n
    my earlier = $x < 1
    my later = $x == 1
    if earlier: (later, earlier) else: (earlier, later)
say: run 0
say: run 1
say: run 2"#,
        "(false, true)\n(false, true)\n(false, false)\n",
    );
}

#[test]
fn ordinary_integer_arithmetic_widens_on_each_overflow() {
    check(
        r#"my run n =
    my $x = n
    my high = $x + 1
    my low = (0 - $x) - 2
    my twice = $x * 2
    (high, low, twice, high > $x and low < 0)
say: run 9223372036854775807"#,
        "(9223372036854775808, -9223372036854775809, 18446744073709551614, true)\n",
    );
}

#[test]
fn resumed_index_reads_follow_the_restored_cell_and_its_old_view() {
    let report = check(
        r#"act pick:
    our get: () -> int
my choose(x: [pick] _) = catch x:
    pick::get(), k -> k 0 + k 1
    v -> v
my run () =
    my $xs = [2, 5]
    my old = $xs
    my i = pick::get()
    if i < builtin::length $xs and $xs[i] > 0:
        &xs[i] = $xs[i] + 10
    [old[i], $xs[0], $xs[1]]
say: choose: run ()"#,
        "[2, 12, 5, 5, 2, 15]\n",
    );
    assert_eq!(report.resumes, 2);
}
