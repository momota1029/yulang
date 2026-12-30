//! Literal tuple iterators preserve the ordinary handler and its cursor.
use super::*;

#[test]
fn literal_fields_keep_the_cursor_on_redo_and_advance_on_next() {
    let r = check(
        r#"my $n = 0
my $s = 0
for (x,y) in [(1,2),(3,4),(5,6),(7,8)]:
    &n += 1
    &s += x*10+y
    if $n == 1: redo
    if x == 3: next
    if x == 5: last
    &s += 100
say: $s
say: $n"#,
        "214\n4\n",
    );
    assert_eq!(r.tuple_windows, 3);
}

#[test]
fn fields_accept_mixed_constants_and_checked_integer_offsets() {
    let r = check(
        r#"for (x,b,y) in [(0-1,true,5),(4+3,false,6),(2*4,true,7)]:
    if b: say: x+y"#,
        "4\n15\n",
    );
    assert_eq!(r.tuple_windows, 3);
}

#[test]
fn iterator_effects_are_eager_even_on_immediate_exit() {
    let r = check(
        r#"my $n = 0
my inc x =
    &n += 1
    x
for (a,b) in [(inc 1,inc 2),(inc 3,inc 4)]:
    say: $n
    say: a+b
    last"#,
        "4\n3\n",
    );
    assert_eq!(r.tuple_windows, 0);
}

#[test]
fn each_resumption_keeps_its_own_literal_row_and_position() {
    let r = check(
        r#"act pick:
    our get: () -> int
my both(x: [pick] _) = catch x:
    pick::get(), k -> both (k 1) + both (k 10)
    v -> v
my run () =
    my $s = 0
    for (x,y) in [(2,3),(4,5)]:
        my z = if x == 2: pick::get() else: 0
        &s += x*y+z
    [$s]
say: both: run ()"#,
        "[27, 36]\n",
    );
    assert_eq!(r.resumes, 2);
    assert_eq!(r.tuple_windows, 3);
}

#[test]
fn four_neighbors_share_inputs_but_observe_each_new_distance() {
    let r = check(
        r#"my w = 4
my $seen = (0..<(w*w)).map \_ -> (0-1)
&seen[0] = 0
my $todo = [0]
my $total = 0
for i in 0..<(w*w):
    if i == builtin::length $todo: last
    my p = $todo[i]
    my x = std::int::mod p w
    my y = std::int::div p w
    my d = $seen[p]
    &total += d
    for (dx,dy) in [(1,0),(0-1,0),(0,1),(0,0-1)]:
        my a = x+dx
        my b = y+dy
        if a > 0-1 and a < w and b > 0-1 and b < w:
            my q = b*w+a
            if $seen[q] < 0:
                &seen[q] = d+1
                &todo += [q]
say: ($total, builtin::length $todo, $seen[15])"#,
        "(48, 16, 6)\n",
    );
    assert_eq!(r.tuple_windows, 64);
    assert_eq!(r.copied_items, 0);
}
