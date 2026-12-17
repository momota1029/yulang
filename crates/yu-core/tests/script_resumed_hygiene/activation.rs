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
