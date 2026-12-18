"""Attribute instruction samples to the nearest symbol in a Linux PIE."""
from bisect import bisect_right
from collections import Counter
from pathlib import Path
import subprocess
import sys

from compile_scripts import inputs
from measure_phases import inputs as docs

out = Path(sys.argv[1]).resolve()
prog = out / "run"
paper = out / "paper.yu"
paper.write_text(docs()["paper"])
if sys.argv[2:] != ["--report"]:
    with (out / "samples").open("wb") as stream:
        subprocess.run([prog, paper, *inputs()], check=True, stdout=stream)

symbols = subprocess.check_output(["nm", "-nC", prog], text=True)
items = [(int(line[:16], 16), line[19:]) for line in symbols.splitlines() if line[0] != " "]
for k in ["1", "2"]:
    counts = Counter()
    for line in (out / "samples").read_text().splitlines():
        which, pc, name = line.split()
        if k != which:
            continue
        if name == "self":
            name = items[bisect_right(items, (int(pc, 16), chr(0x10ffff))) - 1][1]
        counts[name.replace("yu_core::effect::nominal::syntax::", "")] += 1
    print(k, counts.total())
    for name, c in counts.most_common(33):
        print(f"{c:4} {100*c/counts.total():4.1f}", name[:119])
