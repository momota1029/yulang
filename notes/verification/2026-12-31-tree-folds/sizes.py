"""Vary the number of nodes without changing the number of full passes."""
from pathlib import Path
import sys
from trees import emit

d = Path(sys.argv[1]).resolve()
runs = d / "sizes"
cases = runs / "cases"
cases.mkdir(parents=True)
for tag in ("base", "plain", "before", "jit"):
    name = "run-" + tag
    (runs / name).symlink_to(d / name)
chain = (d / "cases/chain.yu").read_text()
tree = (d / "cases/inorder.yu").read_text()
for n in (1, 3, 15, 63, 255, 511, 1023):
    keys = range(1, n + 1)
    emit(cases, f"chain-{n:04}", chain.replace("1..2047", f"1..{n}"),
         6*sum(i*i for i in keys) + sum(range(6)))
    if n == 1:
        continue
    total = 0
    for z in range(6):
        for i in keys:
            z = (31*z + i) % 1000003
        total += z
    emit(cases, f"tree-{n:04}", tree.replace("build 1 2048", f"build 1 {n+1}"), total)
