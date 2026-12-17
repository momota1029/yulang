"""A later shot may restore a larger window than the first one."""

from terms import plus, req

DEPTHS = (1, 2, 3)


def model(initial, callback, move, position, mode, depth):
    def handle(level, arg, term):
        if isinstance(term, int):
            return term
        (op, outer), k = term
        if level == 9:
            return handle(level, arg, k(9))
        if level < outer or (op == "ask" and mode == "guard" and arg == 2):
            return (op, outer), lambda v: handle(level, arg, k(v))
        if op == ("log" if mode == "log" else "ask"):
            return plus(
                handle(level, arg, k(arg)), lambda: handle(level, arg + 2, k(arg))
            )
        return k(arg)

    def go(n):
        if not n:
            return req((initial, 0))

        # The first grant is visible under both delimiters at this depth.
        # A subsequent swap adds a denial for the other operation.
        first = callback == "f"
        if move == "swap" and (depth - n) % 2:
            first = not first
        allowed = depth if move == "swap" else 0

        def invoke():
            return plus(
                req(("ask", allowed if first else 9)),
                lambda: req(("log", 9 if first else allowed)),
            )

        if position == "after":
            body = plus(go(n - 1), invoke)
        else:
            body = plus(invoke(), lambda: go(n - 1))
        return handle(n, n, handle(n, n + 2, body))

    return handle(9, 9, go(depth))


def source(initial, callback, move, position, mode, flat):
    guard = " if not (n == 2)" if mode == "guard" else ""
    shot = "run(n, k n) + run(n + 2, k n)"
    ask, log = ("k n", shot) if mode == "log" else (shot, "k n")
    lines = [
        f"""act ask:
    our get: int -> int
act log:
    our get: int -> int
our top(n:int, x:[ask, log] _) = catch x:
    ask::get v, k -> top(n, k n)
    log::get v, k -> top(n, k n)
    y -> y
our run(n:int, x:[ask, log] _) = catch x:
    ask::get v, k{guard} -> {ask}
    log::get v, k -> {log}
    y -> y
our z x = ask::get x + log::get x"""
    ]
    args = "(n:int, f: int -> [ask] _, g: int -> [log] _)"
    route = "g, f" if move == "swap" else "f, g"
    base = f"{initial}::get 0"
    if flat:
        lines.append(f"our go0{args} = {base}")
    for i in DEPTHS if flat else (None,):
        call = f"go{i - 1 if flat else ''}(n - 1, {route})"
        cb = f"{callback} n"
        terms = (call, cb) if position == "after" else (cb, call)
        body = f"run(n, run(n + 2, {terms[0]} + {terms[1]}))"
        if flat:
            lines.append(f"our go{i}{args} = {body}")
        else:
            lines.append(f"our go{args} = if n == 0: {base} else: {body}")
    for n in DEPTHS:
        lines.append(f"say (top(9, go{n if flat else ''}({n}, z, z)))")
    return "\n".join(lines) + "\n"
