"""Try guarded alternatives in order. An exhausted frame forwards its original parameters."""

from terms import bind, plus, req

HEADER = """act ask:
    our get: int -> int
our top(x: [ask] _) = catch x:
    ask::get v, k -> top (k (9 + v))
    y -> y
"""
GUARDS = {
    "hop": ("a == 2", "x == 1"),
    "same": ("a == 2", "x == 2"),
    "cross": ("b == 6", "b == 5"),
    "outer": ("a == 2", "x == 9"),
    "inner": ("a == 1", "a > 4"),
    "flip": ("x == 0", "a == 5"),
    "skip": ("a == 3", "a == 1"),
    "split": ("x == 1", "a == 2"),
    "both": ("a > 3", "a == 2"),
    "false": ("false", "x == 0"),
    "always": ("false", "true"),
    "block": ("a == 1", "a == 2"),
}


def guard(g, a, b, x):
    if g in ("true", "false"):
        return g == "true"
    key, op, c = g.split()
    v = {"a": a, "b": b, "x": x}[key]
    return v == int(c) if op == "==" else v > int(c)


def oracle(name, shot, end, order, n):
    first, second = GUARDS[name]

    def handle(a, b, t):
        if isinstance(t, int):
            if end == "a":
                return t * 10 + a
            if end == "ab":
                return t * 100 + 10 * a + b
            return t
        x, k = t
        if guard(first, a, b, x):
            left = handle(b, a, k(a))
            if shot in ("twice", "left", "post"):
                val = plus(left, lambda: handle(a + 1, b + 1, k(b)))
                if shot == "post":
                    return bind(val, lambda y: y * 100 + 10 * a + b)
                return val
            return left
        if guard(second, a, b, x):
            right = handle(b, a, k(b))
            if shot in ("twice", "right"):
                return plus(right, lambda: handle(b + 1, a + 1, k(a)))
            return right
        return x, lambda reply: handle(a, b, k(reply))

    def call(n):
        if n == 0:
            return req(0)
        child = call(n - 1)
        if order == "after":
            body = bind(child, lambda lhs: bind(req(n), lambda r: lhs * 10 + r))
        if order == "before":
            body = bind(req(n), lambda lhs: bind(child, lambda r: lhs * 10 + r))
        if order == "both":
            body = bind(
                req(n),
                lambda lhs: bind(
                    child, lambda m: bind(req(n + 4), lambda r: lhs * 100 + m * 10 + r)
                ),
            )
        return handle(n, n + 4, body)

    result = call(n)
    while not isinstance(result, int):
        payload, k = result
        result = k(payload + 9)
    return result


def text(name, shot, end, order, flat, depth):
    first, second = GUARDS[name]
    left = "run(b, a, k a)"
    if shot in ("twice", "left", "post"):
        left += " + run(a + 1, b + 1, k b)"
    if shot == "post":
        left = f"({left}) * 100 + a * 10 + b"
    right = "run(b, a, k b)"
    if shot in ("twice", "right"):
        right += " + run(b + 1, a + 1, k a)"
    y = {"a": "y * 10 + a", "ab": "y * 100 + a * 10 + b", "id": "y"}[end]
    src = (
        HEADER
        + f"""our run(a: int, b: int, action: [ask] _) = catch action:
    ask::get x, k if {first} -> {left}
    ask::get x, k if {second} -> {right}
    y -> {y}
"""
    )

    def step(fn):
        child = fn + "(n - 1)"
        body = {
            "after": f"{child} * 10 + ask::get n",
            "before": f"ask::get n * 10 + {child}",
            "both": f"ask::get n * 100 + {child} * 10 + ask::get (n + 4)",
        }[order]
        return f"run(n, n + 4, {body})"

    if flat:
        src += "our go0(n: int) = ask::get 0\n"
        for i in range(1, depth + 1):
            src += f"our go{i}(n: int) = {step('go' + str(i - 1))}\n"
    else:
        src += f"our go(n: int) = if n == 0: ask::get 0 else: {step('go')}\n"
    for i in range(1, depth + 1):
        src += f"say (top (go{i if flat else ''} {i}))\n"
    return src
