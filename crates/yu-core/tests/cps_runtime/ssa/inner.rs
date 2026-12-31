//! Tail calls inside a fold or handler share the outer transaction.
use super::*;

const GIVE: &str = r"act out:
    our give: int -> int
my inner(n, x) =
    if n == 0: x
    else: inner(n-1, x + out::give n)
my run m = (0..<m).fold 0 \s i -> s + inner(std::int::mod i 5, i)
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
say: total(run 131, 2)";

#[test]
fn each_inner_step_sees_the_previous_reply_and_handler_state() {
    let mut state = 2;
    let mut sum = 0;
    for i in 0..131 {
        sum += i;
        for n in (1..=i % 5).rev() {
            sum += n + state;
            state += 1;
        }
    }
    let r = trial(GIVE, &format!("{}\n", sum + state));
    assert_eq!(
        (r.ssa_steps, r.ssa_requests, r.ssa_rollbacks),
        (131, 260, 0)
    );
}

#[test]
fn the_accumulator_can_supply_a_recursive_argument() {
    let src = r"my gcd(a,b) = if b == 0: a else: gcd(b, std::int::mod a b)
my run n = (1..n).fold 1 \s i -> s+gcd(s,i)
say: run 131";
    let answer = (1..=131i64).fold(1, |s, i| s + num_integer::gcd(s, i));
    let r = trial(src, &format!("{answer}\n"));
    assert_eq!(r.ssa_steps, 131);
}
