"""Compare solve_in endpoints in a single instrumented binary."""
from pathlib import Path
import sys

names = ("read4 whole4 read32 whole32 read128 whole128 alias branches effect escape "
         "first last later list multiple named spread").split()

def read(path):
    data = {}
    for line in Path(path).read_text().splitlines():
        if line.startswith("CASE "):
            _, run, case = line.split()
            sizes, hits = [], []
            data[int(run), int(case)] = sizes, hits
        elif line.startswith("SIZE "):
            sizes.append(tuple(map(int, line.split()[1:])))
        elif line.startswith("HIT "):
            hits.append(int(line.split()[1]))
    return data

eager, sliced = map(read, sys.argv[1:])
assert len(eager) == 2 * (43 + len(names)) and len(sliced) == 2 * (43 + len(names))
print("pass,case,hits,skipped,solves,eager,sliced,eager_logical,sliced_logical,logical_mismatches")
for run in [1, 2]:
    assert not any(sliced[run, i][1] for i in range(43))
    for i, name in enumerate(names):
        before, old = eager[run, i + 43]
        after, hits = sliced[run, i + 43]
        assert not old
        assert [r[2] for r in before] == [r[2] for r in after]
        print(run, name, len(hits), sum(w - 1 for w in hits), len(before),
              *(sum(r[j] for r in rows) for j in [0, 1] for rows in [before, after]),
              sum(a[1] != b[1] for a, b in zip(before, after)), sep=",")
