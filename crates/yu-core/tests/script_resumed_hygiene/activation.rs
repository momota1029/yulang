//! §5.3–5.5. A code address can denote different handlers in one stack.
//! Use different replies at each site so the returned value identifies it.
use super::{ASK, check};

const OUTER: &str = "our top(n: int, action: [ask] _) = catch action:
    ask::get(), k -> top(n, k n)
    v -> v
our z() = ask::get()
";

fn rotate(resumer: &str, base: &str, body: &str, expected: &str) {
    // The initial f sees run(2), but is hidden in the next g slot.
    // The initial g must pass both delimiters and reach top(9).
    let src = format!(
        "{ASK}{OUTER}our run(n: int, action: [ask] _) = catch action:
    ask::get(), k -> {resumer}
    v -> v
our go(n: int, f: () -> [ask] _, g) =
    if n == 0: {base} else: run(n, {body})
say (top(9, go(2, z, z)))"
    );
    check(&src, expected);
}

#[test]
fn requesting_after_return_uses_the_callers_activation() {
    for body in ["go(n - 1, g, f) + g()", "g() + go(n - 1, g, f)"] {
        rotate("run(n, k n)", "0", body, "11");
    }
}

#[test]
fn entering_a_second_bare_shot_replaces_the_first_scopes() {
    // Local sends get 2 then 1. The first shot hides top(5), the second
    // one at the same static address can answer the final callback.
    rotate("top(5, k n)", "f()", "ask::get() + go(n - 1, g, f)", "8");
}

#[test]
fn interrupted_recursion_restores_the_bare_shot_and_its_arguments() {
    // The callback at depth zero and the one just above it both see
    // run(2), the second via a shot installed with argument 5.
    let body = "go(n - 1, g, f) * 10 + g()";
    rotate("top(5, k n)", "f()", body, "259");
    rotate("run(5, k n)", "f()", body, "259");
}

#[test]
fn a_recursive_request_cannot_overwrite_the_reinstalled_argument() {
    let src = format!(
        "{ASK}our run(n: int, action: [ask] _) = catch action:
    ask::get(), k -> run(5, k n)
    v -> v
our go(n: int) = if n == 0: ask::get() else: run(n, go(n - 1) * 10 + ask::get())
say (run(9, go(1)))"
    );
    check(&src, "15");
}

#[test]
fn passing_a_guard_does_not_replace_the_new_parameter_by_its_callers() {
    // Depth 2 accepts the first request, then reinstalls its handler at
    // a = 6. Neither of the other sends may see the old a = 2.
    let src = "act ask:
    our get: int -> int
our top(x: [ask] _) = catch x:
    ask::get v, k -> top (k 9)
    y -> y
our run(a: int, action: [ask] _) = catch action:
    ask::get x, k if a == 2 -> run(6, k 2)
    y -> y
our go(n: int) = if n == 0: ask::get 0 else: run(n, go(n - 1) * 10 + ask::get n)
say (top (go 2))";
    check(src, "299");
    check(
        &src.replace(
            "run(6, k 2)",
            "run(6, k 2)\n    ask::get x, k if x == 2 -> run(7, k 3)",
        ),
        "293",
    );
}

#[test]
fn both_shots_keep_their_parameters_when_the_reply_itself_is_forwarded() {
    check("act ask:
    our get: int -> int
our top(x: [ask] _) = catch x:
    ask::get v, k -> top (k (9 + v))
    y -> y
our run(a: int, b: int, action: [ask] _) = catch action:
    ask::get x, k if false -> run(a + 1, b + 1, k b)
    ask::get x, k if x < 8 and a == 2 -> run(b, a, k (a + ask::get 8)) + run(a + 1, b + 1, k (b + ask::get 8))
    ask::get x, k if x == 2 -> run(a + 1, b + 1, k a)
    y -> y
our go(n: int) = if n == 0: ask::get 0 else: run(n, n + 4, go(n - 1) * 10 + ask::get n)
say (top (go 2))", "4409");
}

#[test]
fn three_distinct_grants_survive_a_rotation_through_a_tail_jump() {
    // The row of the first callback loses ask and log on different
    // moves. The middle move inherits the previous activation.
    let src = format!(
        "{ASK}act log:
    our get: () -> int
our run(n: int, action: [ask, log] _) = catch action:
    ask::get(), k -> run(n, k n)
    log::get(), k -> run(n, k (n + 4))
    v -> v
our make offset x = ask::get() * 10 + log::get() + x + offset
our go(n: int, f: int -> [_] _, g: int -> [ask] _, h: int -> [log] _) =
    if n == 0: f 0 * 1000000 + g 0 * 1000 + h 0 else:
        if n == 2: go(n - 1, g, h, f) else: run(n, go(n - 1, g, h, f))
say (run(9, go(3, make 0, make 100, make 200)))"
    );
    check(&src, "37143297");
}

#[test]
fn a_later_shot_can_overlap_parameters_the_current_request_does_not_touch() {
    // At the final ask the second reinstallation must still see 5.
    // Saving only arguments overwritten on entry produced 352 and 4032.
    for (initial, expected) in [("log", "356"), ("ask", "4128")] {
        let src = format!(
            "act ask:
    our get: int -> int
act log:
    our get: int -> int
our top(n: int, x: [ask, log] _) = catch x:
    ask::get v, k -> top(n, k n)
    log::get v, k -> top(n, k n)
    y -> y
our run(n: int, x: [ask, log] _) = catch x:
    ask::get v, k -> run(n, k n) + run(n + 2, k n)
    log::get v, k -> k n
    y -> y
our z x = ask::get x + log::get x
our go(n: int, f: int -> [ask] _, g: int -> [log] _) =
    if n == 0: {initial}::get 0 else: run(n, run(n + 2, go(n - 1, g, f) + f n))
say (top(9, go(3, z, z)))"
        );
        check(&src, expected);
    }
}
