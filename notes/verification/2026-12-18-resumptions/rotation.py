"""Check rotations, copies, captured grants and pending second shots."""

from itertools import product

from terms import bind
from terms import req as request

DEPTHS = range(4)
OUTER = 9
# Each letter names the source slot of a simultaneous assignment to f, g, h.
# In each pair the second string lists the slots granting ask.
TRANSFERS = [("gf", "f"), ("ff", "f"), ("ghf", "fg"), ("ggf", "g")]
PROFILES = {"core": 8, "rotation": 20, "capture": 12, "shots": 24}


def examples():
    for mode, shape, unit in product(
        ("deep", "resume"), ("digits", "local"), (False, True)
    ):
        yield "core", "gf", "f", mode, shape, unit
    for profile, rules in [
        ("rotation", ("deep", "resume")),
        ("capture", ("resume",)),
        ("shots", ("double", "guard")),
    ]:
        for (order, grants), mode, shape in product(
            TRANSFERS, rules, ("digits", "local", "join")
        ):
            if profile == "rotation" and order == "gf" and shape != "join":
                continue  # Already in core.
            yield profile, order, grants, mode, shape, False


def handle(term, owner, first, later, double=False):
    if isinstance(term, int):
        return term
    target, k = term
    if target != owner:
        return target, lambda x: handle(k(x), owner, first, later, double)
    left = handle(k(first), owner, later, later)
    if not double:
        return left
    return bind(
        left, lambda a: bind(handle(k(first + 1), owner, 6, 6), lambda b: a + b)
    )


def expected(depth, profile, order, grants, mode, shape):
    names = "fgh"[: len(order)]

    def call(n, slots, ambient):
        if n == 0:
            return request(slots["f"][1])
        # The guard at depth one passes the request to the enclosing handler.
        active = mode != "guard" or n > 1
        inside = {}
        for name, (open_path, owner) in slots.items():
            # Regranting cannot reopen an earlier denied crossing.
            allowed = open_path and name in grants
            inside[name] = (allowed, n if allowed and active else owner)
        forwarded = {dst: inside[src] for dst, src in zip(names, order)}
        local = n if active else ambient
        child = call(n - 1, forwarded, local)
        if shape == "local":
            term = bind(request(local), lambda x: bind(child, lambda y: x + y))
        else:
            use = "f" if shape == "join" and n != 2 else names[-1]
            term = bind(
                child, lambda x: bind(request(inside[use][1]), lambda y: x * 10 + y)
            )
        return handle(term, n, n, 5, mode in ("double", "guard")) if active else term

    # The saved wrapper closes over k, protected even from the first run.
    seeds = {name: (profile != "capture" or name == "g", OUTER) for name in names}
    return handle(call(depth, seeds, OUTER), OUTER, OUTER, OUTER)


def source(profile, order, grants, mode, shape, unit, flat):
    names = "fgh"[: len(order)]
    domain, arg, pattern = ("()", "()", "()") if unit else ("int", " 0", " x")
    params = ", ".join(
        s + (f": {domain} -> [ask] _" if s in grants else "") for s in names
    )
    guard = " if n > 1" if mode == "guard" else ""
    resume = "run(5, k n)" if mode == "deep" else "outer(5, k n)"
    if mode in ("double", "guard"):
        resume += " + outer(6, k (n + 1))"
    text = f"""act ask:
    our get: () -> int
our outer(n: int, action: [ask] _) = catch action:
    ask::get(), k -> outer(n, k n)
    v -> v
our run(n: int, action: [ask] _) = catch action:
    ask::get(), k{guard} -> {resume}
    v -> v
our z{pattern} = ask::get()
"""

    def step(fn):
        child = f"{fn}(n - 1, {', '.join(order)})"
        last = names[-1]
        use = f"(if n == 2: {last} else: f)" if shape == "join" else last
        body = (
            f"ask::get() + {child}"
            if shape == "local"
            else f"{child} * 10 + {use}{arg}"
        )
        return f"run(n, {body})"

    if flat:
        text += f"our go0(n: int, {params}) = f{arg}\n"
        for n in list(DEPTHS)[1:]:
            text += f"our go{n}(n: int, {params}) = {step(f'go{n - 1}')}\n"
    else:
        text += f"our go(n: int, {params}) = if n == 0: f{arg} else: {step('go')}\n"
    args = ", ".join(
        "saved" if profile == "capture" and s != "g" else "z" for s in names
    )
    for n in DEPTHS if flat else [""]:
        if profile == "capture":
            text += f"our enter{n}(n: int, k) =\n    my saved x = k x\n    go{n}(n, {args})\n"
            text += f"our test{n} n = enter{n}(n, z)\n"
        else:
            text += f"our test{n} n = go{n}(n, {args})\n"
        text += f"our observe{n} n = outer(9, test{n} n)\n"
    return text + "".join(f"say (observe{n if flat else ''} {n})\n" for n in DEPTHS)
