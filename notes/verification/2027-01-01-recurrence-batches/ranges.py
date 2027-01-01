"""Direct/forwarded calls, either sign and both sides of the fixed-trip guard."""
from itertools import product
from pathlib import Path
import subprocess
import sys

work = Path(sys.argv[1])
folder = work / "ranges"
folder.mkdir()
inputs = []
for n, first, sign, through, repeated in product([31, 32, 65, 1031], [-100, 7], [1, -1],
                                                   [False, True], [False, True]):
    seed = -77 * sign
    init = "i" if repeated else "7"
    call = f"walk i {n} {init}"
    expr = "one i" if through else call
    body = f"""my walk a n b = if n > 0: walk (a-2) (n-1) (b+3*a-n) else: b
my one i = {call}
say: (({first})..<{first+137}).fold ({seed}): \\s i -> s {"+" if sign == 1 else "-"} {expr}
"""
    total = seed
    for i in range(first, first + 137):
        a, b = i, (i if repeated else 7)
        for j in range(n, 0, -1):
            a, b = a - 2, b + 3 * a - j
        total += sign * b
    path = folder / f"g{len(inputs):02}.yu"
    path.write_text(body)
    path.with_suffix(".out").write_text(f"{total}\n")
    inputs.append(path)

assert len(inputs) == 64
for build in sys.argv[2:] or ["before", "after", "latest", "normal"]:
    subprocess.run([work / build / "probe", *inputs], stdout=subprocess.DEVNULL,
                   check=True, timeout=90)
    print(build, len(inputs), "fixed-length folds checked")
