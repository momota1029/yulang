import hashlib, json, sys
from pathlib import Path
if len(sys.argv) != 2:
    raise SystemExit("usage: python3 project-legacy-guard.py EXACT_C651_CHECKOUT")
here = Path(__file__).resolve().parent
pinned = json.loads((here / "legacy-projection.json").read_text())
root = Path(sys.argv[1])
print("import Lean\n\n/- Exact frozen C651 span reader, in a separate namespace. -/\nnamespace Dots.I137.C669.Archived651\n")
for row in pinned["entries"]:
    data = (root / row["path"]).read_bytes()
    actual = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    assert actual == row["sha"], (row["path"], actual)
    lines = data.decode("utf-8").split("\n")
    for lo, hi in row["spans"]:
        print(f"-- {row['path']}:{lo}-{hi}")
        print("\n".join(lines[lo-1:hi]))
        print()
print("end Dots.I137.C669.Archived651")
