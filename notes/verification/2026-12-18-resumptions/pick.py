"""Evaluate effectful guard alternatives and exercise the same saved answer twice."""

from terms import bind, req

HEADER = """act ask:
    our get: int -> int
act pick:
    our yes: () -> bool
our top(x: [ask, pick] _) = catch x:
    ask::get v, k -> top (k (9 + v))
    pick::yes(), k -> top (k true) + top (k false)
    y -> y
"""


def model(condition, fallback, shot, order, depth):
    def handle(a, b, t):
        if isinstance(t, int):
            return t * 100 + 10 * a + b
        x, k = t
        if x == "pick":
            return x, lambda answer: handle(a, b, k(answer))

        def branch(ok):
            if ok:
                first = handle(b, a, k(a))
                if shot == "one":
                    return first
                return bind(
                    first,
                    lambda lhs: bind(handle(a + 1, b + 1, k(b)), lambda r: lhs + r),
                )
            if fallback == "always" or (fallback == "later" and x == 2):
                return handle(a + 1, b + 1, k(b))
            return x, lambda reply: handle(a, b, k(reply))

        if condition == "outer" and a == 1:
            return branch(False)
        return "pick", branch

    def go(n):
        if n == 0:
            return req(0)
        inner = go(n - 1)
        left, right = (inner, req(n)) if order == "after" else (req(n), inner)
        t = bind(left, lambda x: bind(right, lambda y: 10 * x + y))
        return handle(n, n + 4, t)

    def top(t):
        if isinstance(t, int):
            return t
        x, k = t
        return top(k(True)) + top(k(False)) if x == "pick" else top(k(9 + x))

    return top(go(depth))


def source(condition, fallback, shot, order, flat):
    guard = "a > 1 and pick::yes()" if condition == "outer" else "pick::yes()"
    first = "run(b, a, k a)"
    if shot == "two":
        first += " + run(a + 1, b + 1, k b)"
    src = (
        HEADER
        + f"""our run(a: int, b: int, action: [ask] _) = catch action:
    ask::get x, k if {guard} -> {first}
"""
    )
    if fallback != "skip":
        test = " if x == 2" if fallback == "later" else ""
        src += f"    ask::get x, k{test} -> run(a + 1, b + 1, k b)\n"
    src += "    y -> y * 100 + 10 * a + b\n"

    def step(fn):
        call = fn + "(n - 1)"
        expr = (
            call + " * 10 + ask::get n"
            if order == "after"
            else "ask::get n * 10 + " + call
        )
        return f"run(n, n + 4, {expr})"

    if flat:
        src += "our go0(n: int) = ask::get 0\n"
        for n in (1, 2):
            src += f"our go{n}(n: int) = {step('go' + str(n - 1))}\n"
    else:
        src += f"our go(n: int) = if n == 0: ask::get 0 else: {step('go')}\n"
    return src + "".join(f"say (top (go{n if flat else ''} {n}))\n" for n in (1, 2))
