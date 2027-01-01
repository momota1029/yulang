"""Affine tails, checked over Python integers independently of the reduction."""
from pathlib import Path
import sys

out = Path(sys.argv[1]) / "extra"
out.mkdir(exist_ok=True)
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def case(name, params, result, body, initial, which, step, count=4099):
    values = initial
    for n in range(count, 0, -1):
        values = step(n, *values)
    answer = sum(values) if which is None else values[which]
    args = " ".join(f"({i})" for i in initial)
    code = f"my go n {params} = if n == 0: {result} else: go (n-1) {body}\n"
    call = f"go {count} {args}"
    for tag, expr, value in [("digits_", call, answer), ("", f"if {call} > 0: 1 else: 0", int(answer > 0))]:
        path = out / (tag + name + ".yu")
        path.write_text(code + "say: " + expr + "\n")
        path.with_suffix(".out").write_text(str(value) + "\n")


case("counter", "a", "a", "(2*a+n-7)", (3,), 0, lambda n,a: (2*a+n-7,))
case("negative", "a b", "a", "(b+2) (0-a-3*b+n)", (1, 7), 0,
     lambda n,a,b: (b+2, -a-3*b+n))
case("positive", "a b", "b", "b (a+2*b)", (-7, 5), 1,
     lambda n,a,b: (b, a+2*b))
case("mixed", "a b", "b", "(b+1) (3*a+2*b-3)", (-4, 1), 1,
     lambda n,a,b: (b+1, 3*a+2*b-3))
case("third", "a b c", "c", "b c (a+b+c)", (0, 0, 1), 2,
     lambda n,a,b,c: (b, c, a+b+c))
case("unit", "a b", "b", "(a+n) (2*b+1)", (0, 3), 1,
     lambda n,a,b: (a+n, 2*b+1))
for name, seed in [("rank1", (1, 0, 0)), ("rank3", (1, 3, 5))]:
    case(name, "a b c", "a+b+c", "(2*a) (3*b) (0-2*c)", seed, None,
         lambda n,a,b,c: (2*a, 3*b, -2*c))
case("scaled", "a b", "b", "b (a+b)", (10**12, 2*10**12), 1,
     lambda n,a,b: (b, a+b))
