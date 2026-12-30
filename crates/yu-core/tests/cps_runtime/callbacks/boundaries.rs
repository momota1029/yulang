//! §§5.3–5.4. Repeated forwarding reuses the same parameter at distinct activations.
use super::check;

#[test]
fn ordinary_calls_forward_two_callbacks_with_interleaved_activations() {
    // The counter advances by two so this stays outside unit-step SSA.
    // Each callback's activation numbers are also two apart.
    check(
        r"my plus a x = a+x
my sum i f g s =
    if i < 130: sum(i+2, f, g, s + f i + 2 * g i)
    else: s
say: sum(0, plus 1, plus 2, 0)",
        "12805\n",
    );
}

#[test]
fn named_and_hidden_parameters_keep_separate_grants() {
    // Only f can see 30. Forwarding h through f cannot undo hide's protection.
    check(
        r"act ask:
    our get: () -> int
my run(n:int, action:[ask] _) = catch action:
    ask::get(), k -> run(n, k n)
    v -> v
my read x = ask::get() + x
my go(n:int, f:int -> [ask] int, g) =
    if n == 0: run(30, f 1 * 100 + g 2)
    else: go(n-1, f, g)
my hide h = go 33 h h
say: run(7, go 33 read read)
say: run(7, hide read)",
        "3109\n809\n",
    );
}

#[test]
fn returning_the_actual_cancels_only_its_own_crossings() {
    // The actual crosses back to its owner. A newly produced callback keeps
    // the protection, even when it captures the actual.
    check(
        r"act ask:
    our get: () -> int
my read i = ask::get()
my expose(f: _ -> [_] _) = catch f 0: ask::get(), k -> k 30
my hidden n q =
    if n == 0: expose: q read
    else: hidden(n-1, q)
my outer(x:[_] _) = catch x: ask::get(), k -> k 7
say: outer: hidden 0: \x -> x
say: outer: hidden 33: \x -> x
say: outer: hidden 33: \x -> read
say: outer: hidden 33: \x -> \i -> x i + ask::get()",
        "30\n30\n7\n37\n",
    );
}

#[test]
fn a_saved_resumption_crosses_the_same_parameter_many_times() {
    // Neither shot may be intercepted by fire's handler.
    check(
        r"act ask:
    our get: () -> int
my save h = catch ask::get() + h 0:
    ask::get(), k -> k
    v -> \_ -> v
my fire n f i =
    if n == 0: catch f i: ask::get(), k -> k 1000
    else: fire(n-1, f, i)
my saved = save: \x -> ask::get() * 100
say: catch fire 33 saved 1: ask::get(), k -> k 5
say: catch fire 33 saved 2: ask::get(), k -> k 7",
        "501\n702\n",
    );
}
