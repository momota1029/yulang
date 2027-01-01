"""Untimed checks of slot order, repeated readers and the analysis bound."""
from itertools import permutations
from pathlib import Path
import csv
import subprocess
import sys

work = Path(sys.argv[1]).resolve()
folder = work / "permutations"
folder.mkdir()
cases = {}


def add(name, source, answer=35, count=1, direct=1):
    text = f"""act ask:
    our get: int -> int
{source}
say: one 3
"""
    (folder / (name + ".yu")).write_text(text)
    (folder / (name + ".out")).write_text(f"{answer}\n")
    cases[name] = (count, direct)


def chain(name, orders):
    lines = ["my finish " + " ".join(orders[0]) + " = k (a*10+b)"]
    target = "finish"
    for i in range(1, len(orders)):
        fn = "relay" + str(i)
        lines.append(f"my {fn} {' '.join(orders[i])} = {target} {' '.join(orders[i-1])}")
        target = fn
    outer = {"k": "k", "a": "x", "b": "4"}
    args = " ".join(outer[x] for x in orders[-1])
    lines.append(f"""my one i = catch (ask::get i + 1):
    ask::get x, k -> {target} {args}
    v -> v * 100""")
    add(name, "\n".join(lines), direct=int(len(orders) <= 8))


orders = list(permutations("kab"))
for i, first in enumerate(orders):
    for j, last in enumerate(orders):
        chain(f"slots{i}{j}", [first, last])
for length in (7, 8, 9):
    chain(f"chain{length}", (orders * 2)[:length])
add("duplicate", """my finish f g x = f x + g (x+1)
my relay k x = finish k k x
my one i = catch (ask::get i + 1):
    ask::get x, k -> relay k x""", answer=9, count=2, direct=0)
add("twice", """my finish f g x = f x + g (x+1)
my one i = catch (ask::get i + 1):
    ask::get x, k -> finish k k x""", answer=9, count=2, direct=0)
paths = sorted(folder.glob("*.yu"))
for build in ("before", "after", "latest", "normal"):
    result = subprocess.run([work / build / "probe", *paths],
                            text=True, capture_output=True, timeout=60)
    assert result.returncode == 0, (build, result.stderr)
    rows = list(csv.DictReader(result.stdout.splitlines(), delimiter="\t"))
    assert len(rows) == len(cases) == len(paths)
    for row, path in zip(rows, paths):
        name = row["case"]
        assert name == path.stem
        calls, direct = cases[name]
        if build in ("before", "after"):
            direct = 0
        assert int(row["resumes"]) == calls, (build, row)
        assert int(row["shallow"]) == direct, (build, row)
        assert int(row["captures"]) == 1 - direct, (build, row)
    print(build, len(cases), "cases checked")
