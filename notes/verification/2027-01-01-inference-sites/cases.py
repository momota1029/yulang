"""Occurrence order across defaults, shadowing, paths and repeated words."""
from itertools import product
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)


def programs():
    for key, prefix, value, default, body in product(
        ("seed", "基準"),
        ("", "my shifted = 0\n"),
        ("1", "true"),
        ("{k}", "{k}+x", "missing", "step {k}"),
        ("a", "a+{k}", "(a,{k},    {k})", "a+y", "step a"),
    ):
        yield (prefix + """my {k} = {v}
my step u = u
our wrap x =
    my local {{a = {d}, y = a}} = {b}
    local {{}}
say: wrap 3
""".format(k=key, v=value, d=default.format(k=key), b=body.format(k=key)))

    for key, local, expr, arg in product(
        ("call", "適用"),
        ("", "    my {k} = \\v -> v\n", "    my {k} v = (v,v)\n"),
        ("{k} x", "({k} x, {k}   x)", "(\\{k} -> {k}) x", "((\\p -> {k} p) x)",
         "{k} (1+   x)", "missing x", "std::missing x", "({k} x, {k}::missing x)"),
        ("1", "true", "(3,4)"),
    ):
        yield """my {k} u = u
our wrap x =
{local}    my nested y = ({expr}, y)
    nested x
say: wrap {arg}
""".format(k=key, local=local.format(k=key), expr=expr.format(k=key), arg=arg)

    # Include both successful and missing dependencies under wide fan-out.
    for count, name in product((1, 4, 5, 32, 100), ("f", "missing")):
        expr = ", ".join(f"{name}   x" for _ in range(count))
        yield f"my f y = y\nour wrap x = ({expr})\nsay: wrap 7\n"


for index, src in enumerate(programs()):
    (out / f"read{index:04}.yu").write_text(src)
