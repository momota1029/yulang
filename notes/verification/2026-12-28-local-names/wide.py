"""Exercise local environments after promotion, including large spellings."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
for n in (8, 64):
    for label, stem in [("local", "v"), ("prefix", "prefix" * 8)]:
        names = [stem + str(i) for i in range(n)]
        args = " ".join(map(str, range(n)))
        terms = ", ".join(names[i % n] for i in range(320))
        (out / f"{label}{n}.yu").write_text(f"my pick {' '.join(names)} = [{terms}]\npick {args}\n")
