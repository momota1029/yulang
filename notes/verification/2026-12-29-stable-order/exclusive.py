"""Sum exclusive Ir by function in a Callgrind file with one event."""
from collections import Counter
from pathlib import Path
import re
import sys


def exclusive(path):
    data = path.read_text()
    assert re.search(r"^events: Ir$", data, re.M)
    names = dict(re.findall(r"^c?fn=\((\d+)\) (.+)", data, re.M))
    lines = iter(data.splitlines())
    own = Counter()
    for s in lines:
        if s.startswith("fn=("):
            function = names[s[4:].split(")")[0]]
        elif s.startswith("calls="):
            next(lines)
        elif s and s[0] in "*+-0123456789":
            own[function] += int(s.split()[1])
    total = int(re.search(r"^totals: (\d+)$", data, re.M)[1])
    assert sum(own.values()) == total
    return total, own


for arg in sys.argv[1:]:
    path = Path(arg)
    total, own = exclusive(path)
    print(path.stem, total, sep="\t")
    for name, count in own.most_common(12):
        print(name, count, f"{count/total:.2%}", sep="\t")
