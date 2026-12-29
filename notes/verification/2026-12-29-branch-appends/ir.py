"""Include every child of the last-use pass. The compiler is invoked once."""
from pathlib import Path
import re
import sys


def summary(path):
    raw = path.read_text()
    assert re.search(r"^events: Ir$", raw, re.M)
    total = int(re.search(r"^summary: (\d+)$", raw, re.M)[1])
    symbols = dict(re.findall(r"^c?fn=\((\d+)\) (.+)", raw, re.M))
    lines = iter(raw.splitlines())
    callee = ""
    n = ir = 0
    for line in lines:
        if line.startswith("cfn=("):
            callee = symbols[line[5:].split(")")[0]]
        elif line.startswith("calls=") and callee.endswith("::compile::consume::mark"):
            n += int(line[6:].split()[0])
            ir += int(next(lines).split()[1])
    assert n and ir
    return total, n, ir


print("task", "version", "instructions", "calls", "mark_ir", "total_ir", sep="\t")
for folder in map(Path, sys.argv[1:]):
    for stem in ("permuted_pairs", "wvar"):
        words = int((folder/(stem+".code")).read_text())
        total, calls, ir = summary(folder/(stem+".cg"))
        print(stem, folder.name, words, calls, ir, total, sep="\t")
