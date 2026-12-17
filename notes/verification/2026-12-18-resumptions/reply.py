"""Re-entry while computing the argument to a continuation."""

from guards import HEADER
from terms import bind, plus, req

DEPTHS = (1, 2, 3)
REPLY = {"local": "x == 8", "pass": "x == 8 and a > 4", "escape": "false"}
SHAPE = ("before", "after")


def predict(n, guard, shot, shape, value_arm):
    def handle(a, b, term):
        if isinstance(term, int):
            return term * 100 + 10 * a + b if value_arm else term
        payload, k = term
        if payload == 8:
            if guard == "local" or (guard == "pass" and a > 4):
                return handle(a + 1, b + 1, k(b))
        elif a == 2:
            # Install (b,a) before evaluating the reply to the earlier k.
            first = handle(b, a, bind(req(8), lambda r: k(a + r)))
            if shot == "one":
                return first
            return plus(
                first, lambda: handle(a + 1, b + 1, bind(req(8), lambda r: k(b + r)))
            )
        elif payload == 2:
            return handle(a + 1, b + 1, k(a))
        return payload, lambda answer: handle(a, b, k(answer))

    def call(depth):
        if depth == 0:
            return req(0)
        child = call(depth - 1)
        first, second = (
            (req(depth), child) if shape == "before" else (child, req(depth))
        )
        body = bind(first, lambda x: bind(second, lambda y: x * 10 + y))
        return handle(depth, depth + 4, body)

    result = call(n)
    while not isinstance(result, int):
        payload, k = result
        result = k(payload + 9)
    return result


def program(guard, shot, shape, value_arm, flat):
    first = "run(b, a, k (a + ask::get 8))"
    if shot == "two":
        first += " + run(a + 1, b + 1, k (b + ask::get 8))"
    ret = "y * 100 + 10 * a + b" if value_arm else "y"
    src = (
        HEADER
        + f"""our run(a: int, b: int, action: [ask] _) = catch action:
    ask::get x, k if {REPLY[guard]} -> run(a + 1, b + 1, k b)
    ask::get x, k if x < 8 and a == 2 -> {first}
    ask::get x, k if x == 2 -> run(a + 1, b + 1, k a)
    y -> {ret}
"""
    )

    def step(fn):
        child = f"{fn}(n - 1)"
        left, right = (
            ("ask::get n", child) if shape == "before" else (child, "ask::get n")
        )
        return f"run(n, n + 4, {left} * 10 + {right})"

    if flat:
        src += "our go0(n: int) = ask::get 0\n"
        for n in DEPTHS:
            src += f"our go{n}(n: int) = {step(f'go{n - 1}')}\n"
    else:
        src += f"our go(n: int) = if n == 0: ask::get 0 else: {step('go')}\n"
    return src + "".join(f"say (top (go{n if flat else ''} {n}))\n" for n in DEPTHS)
