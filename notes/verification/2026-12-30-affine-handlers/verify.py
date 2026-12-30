"""Check all values separately from timing. The first 2,048 items may stay portable."""
from pathlib import Path
import sys

root, label = Path(sys.argv[1]), sys.argv[2]
rows = (root / f"paths-{label}.tsv").read_text().splitlines()
files = {path.stem: path for part in ("timed", "edges")
         for path in (root / part).glob("*.yu")}
assert len(rows) == len(files)
for line in rows:
    key, steps, requests, stops, native, rollbacks = line.split()
    path = files.pop(key)
    exp = list(map(int, path.with_suffix(".counts").read_text().split()))
    n = int(key.split("_")[1])
    if n < 64 or label in ("base", "before"):
        exp = [0, 0, 0]
    prefix = 128 if label == "pilot" else 2048
    compiled = max(0, exp[0]-prefix) if n >= 32768 and label in ("jit", "pilot", "tuned") else 0
    expected = [*exp, compiled, 0]
    actual = list(map(int, [steps, requests, stops, native, rollbacks]))
    assert actual == expected, (key, actual, expected)
assert not files
print(label, len(rows), "checked")
