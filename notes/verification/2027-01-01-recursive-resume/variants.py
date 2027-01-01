"""Untimed checks of simultaneous updates, different shot positions and aliases."""
import csv
from itertools import permutations
from pathlib import Path
import subprocess
import sys

work = Path(sys.argv[1]).resolve()
folder = work / "variants"
folder.mkdir()
cases = {}


def case(code, argument, answer, captures=0, callbacks=1):
    name = f"v{len(cases):03}"
    source = f"""act ask:
    our get: int -> int
{code}
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> {argument}
    v -> v * 100
say: one 3
"""
    (folder / (name + ".yu")).write_text(source)
    (folder / (name + ".out")).write_text(f"{answer}\n")
    cases[name] = captures, callbacks


def resume(x):
    return x * 2 + 1


# All 24 argument orders. Update three registers in parallel. The
# incoming parameter x and the local parameter a are different slots.
for order in permutations("knab"):
    def args(values):
        return " ".join(values[x] for x in order)

    updates = args(dict(k="k", n="(n-1)", a="(a+n)", b="(b-n)"))
    body = f"my send {' '.join(order)} = if n == 0: k (a-b) else: send {updates}"
    for n in (0, 1, 17):
        actuals = args(dict(k="k", n=str(n), a="x", b="5"))
        case(body, f"send {actuals}", resume(3 - 5 + n * (n+1)))

# Passing the same callback twice must materialize it even though
# there is only one tail call on this branch.
case("""my both f g x = f x + g (x+1)
my send k x = if x < 4: both k k x else: k x""",
     "send k x", resume(3) + resume(4), 1, 2)
for n in (0, 1, 7, 48):
    case("""my send k x n = if n == 0: k x else: send k (x-3) (n-1)""",
         f"send k x {n}", resume(3 - 3*n))
    case("""my send k x n = if n == 0: k x else: send k (x*2) (n-1)""",
         f"send k x {n}", resume(3 * 2**n))

# Both the count and the endpoint have limits. A failed guard replays
# the original argument, including arbitrary precision integer promotion.
for x, step in [(2**63 - 2, "+"), (-2**63 + 1, "-")]:
    case(f"my send k x n = if n == 0: k x else: send k (x{step}1) (n-1)",
         f"send k ({x}) 3", resume(x + (3 if step == "+" else -3)), 1)
case("", "if x < 4: k x + k (x+1) else: k x", resume(3) + resume(4), 1, 2)
case("", "if x < 2: k x + k (x+1) else: k x", resume(3))

for build in sys.argv[2:] or ("before", "after", "latest", "normal"):
    result = subprocess.run([work / build / "probe", *sorted(folder.glob("*.yu"))],
                            text=True, capture_output=True, timeout=90)
    assert result.returncode == 0, (build, result.stdout[-180:], result.stderr)
    rows = list(csv.DictReader(result.stdout.splitlines(), delimiter="\t"))
    assert len(rows) == len(cases)
    for row in rows:
        captures, calls = cases[row["case"]]
        if build in ("before", "after"):
            captures = 1
        assert int(row["resumes"]) == calls, (build, row)
        assert int(row["captures"]) == captures, (build, row)
        assert int(row["shallow"]) == 1 - captures, (build, row)
    print(build, len(cases), "cases checked")
