"""Cross two handler activations with interleaved operations and failed guards."""

from terms import bind, plus, req

DEPTHS = (1, 2, 3)
HEADER = """act ask:
    our get: int -> int
    our note: int -> int
our top(x: [ask] _) = catch x:
    ask::get v, k -> top (k (9 + v))
    ask::note v, k -> top (k (19 + v))
    y -> y
"""


def model(shape, adjust, shot, sequence, position, n):
    def handle(who, a, b, term):
        if isinstance(term, int):
            return term + a * 10 + b
        (op, x), k = term
        preferred = 2 if who == "alpha" else 3
        if op == "get" and x == preferred:
            dest = "beta" if adjust == "switch" else who
            left = handle(dest, b, a + 1, k(a))
            if shot == "double":
                return plus(left, lambda: handle(who, b + 1, a, k(b)))
            return left
        if op == "note" and a == preferred:
            return handle(who, b, a, k(a + x))
        if op == "get" and (x == a or x == b):
            return handle(who, b + 1, a + 2, k(b + x))
        # Start at the first matching arm of the next handler.
        return (op, x), lambda v: handle(who, a, b, k(v))

    def call(depth):
        if depth == 0:
            return req(("get", 0))
        child = call(depth - 1)
        extra = req(("note" if sequence == "note" else "get", depth))
        body = bind(child, lambda x: bind(extra, lambda y: x * 10 + y))
        if sequence == "both":
            inner = body
            body = bind(req(("note", depth)), lambda x: bind(inner, lambda y: x + y))
        pair = ("alpha", "beta")
        if depth == 2:
            pair = {"reverse": ("beta", "alpha"), "drop": ("beta",), "same": pair}[
                shape
            ]
        for who in reversed(pair):
            offset = 4 if who == "alpha" else 7
            body = handle(who, depth, depth + offset, body)
        return body

    result = call(n)
    while not isinstance(result, int):
        (op, x), k = result
        result = k((9 if op == "get" else 19) + x)
    return result


def program(shape, adjust, shot, sequence, position, flat):
    src = HEADER
    for who in ("beta", "alpha"):
        preferred = 2 if who == "alpha" else 3
        dest = "beta" if adjust == "switch" else who
        arm = f"{dest}(b, a + 1, k a)"
        if shot == "double":
            arm += f" + {who}(b + 1, a, k b)"
        src += f"our {who}(a: int, b: int, action: [ask] _) = catch action:\n"
        # A skipped arm may not affect the same operation at another owner.
        if who == position:
            src += "    ask::get x, k if x == 42 -> k 42\n"
            src += "    ask::note x, k if a == 42 -> k 43\n"
            src += "    ask::get x, k if x == 43 -> k 44\n"
        src += f"""    ask::get x, k if x == {preferred} -> {arm}
    ask::note x, k if a == {preferred} -> {who}(b, a, k (a + x))
    ask::get x, k if x == a -> {who}(b + 1, a + 2, k (b + x))
    ask::get x, k if x == b -> {who}(b + 1, a + 2, k (b + x))
    y -> y + a * 10 + b
"""

    def step(fn, layer):
        op = "note" if sequence == "note" else "get"
        body = f"{fn}(n - 1) * 10 + ask::{op} n"
        if sequence == "both":
            body = f"ask::note n + {body}"
        normal = f"alpha(n, n + 4, beta(n, n + 7, {body}))"
        middle = {
            "reverse": f"beta(n, n + 7, alpha(n, n + 4, {body}))",
            "drop": f"beta(n, n + 7, {body})",
            "same": normal,
        }[shape]
        if layer is not None:
            return middle if layer == 2 else normal
        return normal if shape == "same" else f"if n == 2: {middle} else: {normal}"

    if flat:
        src += "our go0(n: int) = ask::get 0\n"
        for n in DEPTHS:
            src += f"our go{n}(n: int) = {step('go' + str(n - 1), n)}\n"
    else:
        src += f"our go(n: int) = if n == 0: ask::get 0 else: {step('go', None)}\n"
    return src + "".join(f"say (top (go{n if flat else ''} {n}))\n" for n in DEPTHS)
