"""Untimed differential checks. Compute each answer with an ordinary Python loop."""
import csv
from itertools import permutations
from pathlib import Path
import subprocess
import sys

work = Path(sys.argv[1]).resolve()
builds = sys.argv[2:] or ("before", "after", "latest", "normal")
# Both revisions already optimize the old routes. Drop just the expectations
# for the earlier, pre-route baseline from the historical 85-case check.
previous = Path(__file__).resolve().parents[1] / "2027-01-01-recursive-resume/variants.py"
old = previous.read_text()
guard = '        if build in ("before", "after"):\n            captures = 1\n'
assert old.count(guard) == 1
subprocess.run([sys.executable, "-B", "-", work, *builds],
               input=old.replace(guard, ""), text=True, check=True)

folder = work / "variants"
expected = {}


def add(body, actual, answer, effect=True):
    name = f"w{len(expected):03}"
    if effect:
        program = f"""act ask:
    our get: int -> int
{body}
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> {actual}
    v -> v * 100
say: one 3
"""
        answer = answer * 2 + 1
    else:
        program = f"{body}\nsay: {actual}\n"
    (folder / (name + ".yu")).write_text(program)
    (folder / (name + ".out")).write_text(f"{answer}\n")
    expected[name] = int(effect)


# Read the original value of a in b's update, regardless of slot order.
for effect in (False, True):
    for order in permutations("knab" if effect else "nab"):
        def args(values):
            return " ".join(values[x] for x in order)

        updates = args(dict(k="k", n="(n-1)", a="(a+n)", b="(b+a)"))
        stop = "k (a-b)" if effect else "a-b"
        body = f"my send {' '.join(order)} = if n == 0: {stop} else: send {updates}"
        for count in (0, 1, 8, 9, 32):
            a, b = 3, 5
            for n in range(count, 0, -1):
                a, b = a + n, b + a
            values = args(dict(k="k", n=str(count), a="x" if effect else "3", b="5"))
            add(body, f"send {values}", a - b, effect)

# Change both parameter order and operation at each hop, with distinct exits.
body = """my ping n k a b = if n == 0: k (a-b) else: pong (a+n) (n-1) k (b+a)
my pong a n k b = if n == 0: k (b-a) else: ping (n-1) k (a+2) (b-a)"""
for count in (0, 1, 2, 3, 7, 8, 16, 17, 30, 31, 32, 33, 34, 35, 48, 49, 64, 65):
    a, b = 3, 5
    for i in range(count):
        a, b = (a + 2, b - a) if i % 2 else (a + count - i, b + a)
    add(body, f"ping {count} k x 5", b - a if count % 2 else a - b)

assert len(expected) == 168
paths = sorted(folder.glob("w*.yu"))
for build in builds:
    result = subprocess.run([work / build / "probe", *paths],
                            text=True, capture_output=True, timeout=90)
    assert result.returncode == 0, (build, result.stdout[-180:], result.stderr)
    rows = list(csv.DictReader(result.stdout.splitlines(), delimiter="\t"))
    assert [r["case"] for r in rows] == sorted(expected)
    for row in rows:
        count = expected[row["case"]]
        assert int(row["requests"]) == int(row["resumes"]) == count, (build, row)
    print(build, len(rows), "additional cases checked")
