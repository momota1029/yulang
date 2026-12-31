"""Keep the shape and the amount of work fixed, varying the embedded multiplier."""
from pathlib import Path
import sys

root = Path(sys.argv[1])
cases = root / "cases"
folder = root / "many"
folder.mkdir()
source = (cases / "bank.yu").read_text()
assert source.count("k*37") == 1
for a in (37, 11, 17, 21, 27, 31, 41, 43, 47, 53, 59, 63, 67):
    rows = [(1000, 0)] * 100
    for k in range(5000):
        i, j, m = (k * a) % 100, (k * 61 + 1) % 100, k % 50
        x, steps = rows[i]
        y, other = rows[j]
        if x >= m and i != j:
            rows[i] = (x - m, steps + 1)
            rows[j] = (y + m, other + 1)
    total = sum(i * x + n for i, (x, n) in enumerate(rows))
    if a == 37:
        assert total == int((cases / "bank.out").read_text())
    (folder / f"bank{a}.yu").write_text(source.replace("k*37", f"k*{a}"))
    (folder / f"bank{a}.out").write_text(f"{total}\n")

for path in (root / "walk/cases").iterdir():
    (folder / path.name).write_bytes(path.read_bytes())

here = Path(__file__).resolve().parent
(folder / "batch.yu").write_bytes((here.parent / "2026-12-30-ssa-native-reuse/batch.yu").read_bytes())
answer = sum(7*j + sum(range(j, 32769)) for j in range(12))
(folder / "batch.out").write_text(f"{answer}\n")
assert len(list(folder.glob("*.yu"))) == 27
