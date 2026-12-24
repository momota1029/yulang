//! Compare the scalar interpreter, the register image and observation mode.
//! The small cases keep the normal VM exercised even after loop selection.
use super::*;

#[test]
fn signed_division_preserves_truncation_and_widens_at_the_operation() {
    check(
        r#"my test x y =
    say: builtin::int_div x y
    say: builtin::int_mod x y
test (-17) 3
test 17 (-3)
test (-17) (-3)
test (-9223372036854775808) (-1)
test 922337203685477580812345 7"#,
        "-5\n-2\n-5\n2\n5\n-2\n9223372036854775808\n0\n131762457669353940116049\n2\n",
    );
}

#[test]
fn stores_respect_the_visible_origin_and_all_previous_owners() {
    check(
        r#"my $xs = [4,3,2,1]
my saved = $xs
for i in 0..3:
    &xs[i] = $xs[i] + 10
say saved
say $xs
my rest = case $xs:
    [_,..ys] -> ys
    [] -> []
my $pieces = rest
&pieces[0] = 0
say rest
say $pieces"#,
        "[4, 3, 2, 1]\n[14, 13, 12, 11]\n[13, 12, 11]\n[0, 12, 11]\n",
    );
}

#[test]
fn packed_cells_detach_from_snapshots_and_admit_wider_writes() {
    check(
        r#"my $flags = (0..<520).map: \_ -> true
my previous = $flags
&flags[0] = false
&flags[519] = false
say: (previous[0], previous[519], $flags[0], $flags[519])
my $xs = (0..<520).map: \i -> i * i
my shared = $xs
&xs[17] = 4
&xs[18] = 18446744073709551616
say: (shared[17], shared[18], $xs[17], $xs[18])"#,
        "(true, true, false, false)\n(289, 324, 4, 18446744073709551616)\n",
    );
}

#[test]
fn two_resumptions_each_keep_the_suspended_state() {
    check(
        r#"act ask:
    our get: () -> int
my choose (f:[ask] _) = catch f:
    ask::get (), k -> k 41 + k 80
    x -> x
my run () =
    my $a = [1,2,3]
    &a[1] = ask::get ()
    $a
say: choose: run ()"#,
        "[1, 41, 3, 1, 80, 3]\n",
    );
}
