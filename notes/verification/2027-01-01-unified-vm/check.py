"""Compare bytes, diagnostics and independent answers for the four CLIs."""
import csv
from decimal import Decimal
from pathlib import Path
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
notes = Path(__file__).resolve().parent.parent
with (notes / "2026-12-30-ssa/daily.csv").open() as f:
    daily = {r["case"]: Decimal(r["result"]) for r in csv.DictReader(f) if r["engine"] == "base"}

programs = sorted((root / "inputs").glob("*/*.yu"))
for group in ["special", "coverage"]:
    programs.extend(sorted((root / group).glob("*.yu")))
assert len(programs) == 163
print("case", "bytes", "warnings", sep="\t")
for p in programs:
    answers = []
    for build in ["before", "latest", "after", "normal"]:
        out = subprocess.run([root / build / "yuami", "run", p], capture_output=True, timeout=25)
        assert out.returncode == 0, (build, p, out.stderr)
        answers.append((out.stdout, out.stderr))
    assert len(set(answers)) == 1, (p, answers)
    data, err = answers[0]
    if p.parent.name == "control":
        assert Decimal(data.decode().strip()) == daily[p.stem], p
    else:
        assert data == p.with_suffix(".out").read_bytes(), (p, data)
    print(p.relative_to(root), len(data), len(err), sep="\t")
