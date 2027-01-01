"""Move the continuation and the countdown independently, including at a seam."""
from itertools import permutations
from pathlib import Path
import subprocess
import sys

work = Path(sys.argv[1])
folder = work / "orders"
folder.mkdir(exist_ok=True)
paths = []
header = """act ask:
    our get: int -> int
"""


def args(order, **values):
    return " ".join(str(values[x]) for x in order)


def helper(order, name, other_order, other, stop):
    actual = args(other_order, n="(n-1)", a="b", b="(a+b)", k="k")
    return f"my {name} {' '.join(order)} = if n == 0: {stop} else: {other} {actual}\n"


for order in permutations("nakb"):
    for mutual in (False, True):
        if mutual:
            other = order[1:]+order[:1]
            body = (helper(order, "go", other, "step", "k a") +
                    helper(other, "step", order, "go", "k (b+10)"))
        else:
            body = helper(order, "go", order, "go", "k a")
        for n in ((511, 512, 513) if mutual else (255, 256, 257)):
            a, b = 3, 5
            for _ in range(n):
                a, b = b, a+b
            expected = 2*(b+10 if mutual and n % 2 else a)+1
            call = args(order, n=n, a="x", b=5, k="k")
            src = header + body + f"""my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> go {call}
    v -> 7
say: one 3
"""
            path = folder / f"order{len(paths)}.yu"
            path.write_text(src)
            path.with_suffix(".out").write_text(f"{expected}\n")
            paths.append(path)
assert len(paths) == 144
for version in sys.argv[2:] or ("before", "after", "latest", "normal"):
    subprocess.run([work/version/"probe", *paths], stdout=subprocess.DEVNULL,
                   check=True, timeout=120)
    print(version, len(paths), "shot orders checked")
