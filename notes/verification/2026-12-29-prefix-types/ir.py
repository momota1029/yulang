"""Collect direct and recursive calls inside the checked interval."""
from pathlib import Path
import re
import sys


def summary(path):
    raw = path.read_text()
    assert re.search(r"^events: Ir$", raw, re.M)
    total = int(re.search(r"^summary: (\d+)$", raw, re.M)[1])
    symbols = dict(re.findall(r"^c?fn=\((\d+)\) (.+)", raw, re.M))
    caller = callee = ""
    casts = gets = appends = 0
    for line in raw.splitlines():
        if line.startswith("fn=("):
            caller = symbols[line[4:].split(")")[0]].split("'")[0]
        elif line.startswith("cfn=("):
            callee = symbols[line[5:].split(")")[0]].split("'")[0]
        elif line.startswith("calls="):
            n = int(line[6:].split()[0])
            if caller.endswith("::V>::widen") and callee.endswith("::V>::widen"):
                casts += n
            if caller.endswith("::Sequence>::materialize") and callee.endswith("::Sequence>::get"):
                gets += n
            if caller.endswith("::V>::append") and callee.endswith("::V>::extend"):
                appends += n
    return total, appends, casts, gets


if __name__ == "__main__":
    print("task", "version", "total_ir", "extend", "element_cast", "materialize_get", sep="\t")
    for folder in map(Path, sys.argv[1:]):
        for path in sorted(folder.glob("*.cg")):
            print(path.stem, folder.name, *summary(path), sep="\t")
