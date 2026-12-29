"""Full dynamic tables, retaining all arguments and both leaf endpoints."""
from pathlib import Path
import operator
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(20000)


def case(folder, name, x, stop, a, b, op, leaf=None):
    first = stop - 1 if a > 0 else stop + 1
    guard = ">" if a > 0 else "<"
    join = {"+": operator.add, "-": operator.sub, "*": operator.mul}[op]
    step = 1 if a < 0 else -1
    base = "n" if leaf is None else str(leaf)
    src = f"""my f n =
    if n {guard} {first}: {base}
    else: f(n{a:+d}) {op} f(n{b:+d})
say: f ({x})
"""
    values = {}

    def at(i):
        if (i-stop)*step <= 0:
            return i if leaf is None else leaf
        return values[i]

    for k in range(stop+step, x+step, step):
        values[k] = join(at(k+a), at(k+b))
    (folder / f"{name}.yu").write_text(src)
    (folder / f"{name}.out").write_text(str(values[x])+"\n")


def create(folder):
    folder.mkdir(exist_ok=True)
    for n in (92, 93, 128, 129, 130, 512, 2048, 8192):
        case(folder, f"fib-{n}", n, 1, -1, -2, "+")
    for n in (261, 999, 1779):
        case(folder, f"mix-{n}", n, 1, -2, -3, "-")
        case(folder, f"up-{n}", -n, 1, 5, 2, "-")
        case(folder, f"reverse-{n}", n, 1, -3, -1, "-")
    case(folder, "large-delta", 9501, 0, -2, -2147483647, "-")
    case(folder, "balanced", 12003, 0, -30, -18, "+")
    case(folder, "bits", 5001, 0, -1, -1, "+", 1)
    case(folder, "product", 2000, 0, -1, -3, "*", -1)
    case(folder, "reversed", -4321, 2, 1, 3, "+")
    case(folder, "far", 4207, -1, -3, -101, "-")
    case(folder, "flat", -2402, -2, 2, 11, "+", 3)


if __name__ == "__main__":
    create(Path(sys.argv[1]))
