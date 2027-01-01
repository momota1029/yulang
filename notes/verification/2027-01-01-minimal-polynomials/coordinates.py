"""Vary parameter order, the degree, the counter position and the coupling."""
from itertools import permutations
from pathlib import Path
import subprocess
import sys

work = Path(sys.argv[1])
root = work / "coordinates"
root.mkdir(exist_ok=True)
inputs = []
for order in permutations("nabc"):
    def args(**values):
        return " ".join(str(values[k]) for k in order)

    # Split geometric components, a zero root, a shared unit root,
    # and coupled coordinates with and without an affine residual.
    for updates, step in [
        (("(a+n)", "(3*b+1)", "(0-2*c)"), lambda n,a,b,c: (a+n, 3*b+1, -2*c)),
        (("(n-3)", "(0-3*b-n)", "(4*c+7)"), lambda n,a,b,c: (n-3, -3*b-n, 4*c+7)),
        (("(a+n+b)", "(2*b+1)", "(0-c)"), lambda n,a,b,c: (a+n+b, 2*b+1, -c)),
        (("b", "c", "(2*a-c)"), lambda n,a,b,c: (b, c, 2*a-c)),
        (("(b+3)", "(0-a-3*b+n)", "(a+c)"), lambda n,a,b,c: (b+3, -a-3*b+n, a+c)),
        (("b", "(a+b)", "c"), lambda n,a,b,c: (b, a+b, c)),
    ]:
        body = args(n="(n-1)", a=updates[0], b=updates[1], c=updates[2])
        for count in (263, 264, 1027):
            a, b, c = (10**12, 2*10**12, -5) if updates[2] == "c" else (13, -7, 11)
            start = args(n=count, a=f"({a})", b=f"({b})", c=f"({c})")
            for n in range(count, 0, -1):
                a, b, c = step(n, a, b, c)
            path = root / f"coord{len(inputs)}.yu"
            path.write_text(f"my go {' '.join(order)} = if n == 0: a+31*b-7*c else: go {body}\n"
                            f"say: go {start}\n")
            path.with_suffix(".out").write_text(f"{a+31*b-7*c}\n")
            inputs.append(path)
assert len(inputs) == 432
for version in sys.argv[2:] or ("before", "after", "latest", "normal"):
    subprocess.run([work / version / "probe", *inputs], stdout=subprocess.DEVNULL,
                   check=True, timeout=120)
    print(version, len(inputs), "coordinate checks passed")
