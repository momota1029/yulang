"""Run both versions of each CLI and check all generated answers."""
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
assert len(programs) == 148
print("build", "case", "bytes", "warnings", sep="\t")
for build in ["latest", "normal"]:
    for p in programs:
        answers = []
        for binary in ["yuami", "yuami-helper"]:
            out = subprocess.run([root / build / binary, "run", p], capture_output=True, timeout=10)
            assert out.returncode == 0, (p, out.stderr)
            answers.append((out.stdout, out.stderr))
        assert answers[0] == answers[1], (p, answers)
        data, err = answers[0]
        if p.parent.name == "control":
            assert Decimal(data.decode().strip()) == daily[p.stem], p
        else:
            assert data == p.with_suffix(".out").read_bytes(), (p, data)
        print(build, p.relative_to(root / "inputs"), len(data), len(err), sep="\t")
