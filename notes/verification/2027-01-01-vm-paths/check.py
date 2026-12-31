"""Verify all CLI builds against each other and against independent answers."""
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
programs.extend(sorted((root / "special").glob("*.yu")))
assert len(programs) == 155
print("build", "case", "bytes", "warnings", sep="\t")
for build, versions in [("jit", ("before", "latest")), ("plain", ("after", "normal"))]:
    for p in programs:
        answers = []
        executables = ["yuami", "yuami-ordered"]
        if build == "plain" and "--checked" in sys.argv:
            executables.append("yuami-checked")
        for binary in (root / v / b for v in versions for b in executables):
            out = subprocess.run([binary, "run", p], capture_output=True, timeout=10)
            assert out.returncode == 0, (p, out.stderr)
            answers.append((out.stdout, out.stderr))
        assert len(set(answers)) == 1, (p, answers)
        data, err = answers[0]
        if p.parent.name == "control":
            assert Decimal(data.decode().strip()) == daily[p.stem], p
        else:
            assert data == p.with_suffix(".out").read_bytes(), (p, data)
        print(build, p.relative_to(root), len(data), len(err), sep="\t")
