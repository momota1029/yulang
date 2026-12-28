"""Report entry costs in a Callgrind Ir file. Missing edges may have been inlined."""
from collections import Counter
import json
from pathlib import Path
import re
import sys


def graphs(path):
    data = path.read_text()
    assert re.search(r"^events: Ir$", data, re.M)
    symbols = dict(re.findall(r"^c?fn=\((\d+)\) (.+)", data, re.M))
    entries = Counter()
    lines = iter(data.splitlines())
    for line in lines:
        if line.startswith("cfn=("):
            name = symbols[line.split("(", 1)[1].split(")", 1)[0]]
        elif line.startswith("calls="):
            count = int(line[6:].split()[0])
            cost = int(next(lines).split()[1])
            for key in ("build", "edge", "reach", "walk", "residual"):
                owners = ("Graph", "Residuals")
                if any(name.endswith(f"effects::graph::{owner}>::{key}") for owner in owners):
                    entries[key + "_calls"] += count
                    entries[key + "_ir"] += cost
    return dict(entries)


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        path = Path(arg)
        task, variant = path.stem.split("-", 1)
        print(json.dumps(dict(task=task, variant=variant, **graphs(path))))
