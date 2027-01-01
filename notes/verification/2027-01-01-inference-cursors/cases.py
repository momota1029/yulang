"""Focused differential inputs. Keep source text and names independent of the worker."""
from itertools import product
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)


def programs():
    # The names of parameters must expire before the next declaration.
    # Defaults may depend on an earlier input and on the captured outer.
    for head, body, seed in product(
        ("f a b", "f(a,b)", "f a (b:int)", "f a {b = a+x}",
         "f a {b = missing}", "f(a,a)", "f a a", "f a _", "f a (b as other)", "f()"),
        ("a", "b", "x", "a+b", "other", "(a,x)", "missing"),
        ("3", "true"),
    ):
        invoke = "f()" if head == "f()" else "f 1 {a:1,}" if "{" in head else "f 1 2"
        yield f"""my a = 4
my b = 7
my wrap x =
    my {head} = {body}
    my after() = (a, b)
    ({invoke}, after())
say: wrap {seed}
"""

    # All prefixes of a curried application, including grouped partials.
    for params, result, call in product(
        ("a b c", "a (b:int) c", "a a c", "_ b c", "a (b:bool) c", "a b _"),
        ("a", "b", "c", "(a,b,c)", "a+b+c"),
        ("f 1 2 3", "(f 1) 2 3", "((f 1) 2) 3", "(f 1 2) 3", "f(1,2,3)"),
    ):
        yield f"""my outer x =
    my f = \\{params} -> {result}
    my p = {call}
    p
say: outer 0
"""

    for name, actual, use in product(
        ("id", "copy", "再利用"),
        ("id", "(id)", "id id", "(id id)", "id: id", "\\x -> x", "missing"),
        ("1", "true", "(1,2)", "[1]", "[]"),
    ):
        yield f"""my id x = x
my local y =
    my {name} = {actual}
    ({name} y, {name} {use})
say: local 2
"""


for index, src in enumerate(programs()):
    (out / f"cursor{index:04}.yu").write_text(src)
