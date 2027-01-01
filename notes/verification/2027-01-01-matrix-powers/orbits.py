"""Every parameter order, a drifting period and short orbits in expanding maps."""
from itertools import permutations
from pathlib import Path
import subprocess
import sys

work = Path(sys.argv[1])
root = work / "orbits"
root.mkdir(exist_ok=True)
inputs = []
# On a=c the large coefficient vanishes at each step. Outside this
# invariant subspace the same map grows rapidly. Vary period and residue.
rules = [
    ("(a+1)", lambda a,b: a+1),       # period two with drift
    ("(0-a-b)", lambda a,b: -a-b),    # three
    ("(0-a)", lambda a,b: -a),        # four
    ("(b-a)", lambda a,b: b-a),       # six
]
for order in permutations("nabc"):
    def args(values):
        return " ".join(str(values[k]) for k in order)
    for rhs, update in rules:
        for n in (263, 264, 265, 1031):
            params = " ".join(order)
            body = args(dict(n="(n-1)", a="(b+1000000000*(a-c))", b=rhs, c="b"))
            init = args(dict(n=n, a=7, b=11, c=7))
            a, b, c = 7, 11, 7
            for _ in range(n):
                a, b, c = b + 1000000000*(a-c), update(a, b), b
            src = (f"my go {params} = if n == 0: a+31*b-7*c else: go {body}\n"
                   f"say: go {init}\n")
            path = root / f"orbit{len(inputs)}.yu"
            path.write_text(src)
            path.with_suffix(".out").write_text(f"{a+31*b-7*c}\n")
            inputs.append(path)
assert len(inputs) == 384
for version in sys.argv[2:] or ("before", "after", "latest", "normal"):
    subprocess.run([work/version/"probe", *inputs], stdout=subprocess.DEVNULL,
                   check=True, timeout=120)
    print(version, len(inputs), "orbits checked")
