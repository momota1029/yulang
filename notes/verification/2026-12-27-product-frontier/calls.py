"""Count calls recorded for the row solver in a Callgrind profile."""
import json
from pathlib import Path
import re
import sys


def counts(path):
    profile = path.read_text()
    functions = dict(re.findall(r"^c?fn=\((\d+)\) (.+)$", profile, re.M))
    calls = dict.fromkeys(("Graph>::initial_shapes", "Classes>::merge", "Classes>::close"), 0)
    for i, count in re.findall(r"^cfn=\((\d+)\).*\ncalls=(\d+) ", profile, re.M):
        name = functions.get(i, "")
        if "::script::rows::" not in name:
            continue
        symbol = "::".join(name.rsplit("::", 2)[-2:])
        if symbol in calls:
            calls[symbol] += int(count)
    return calls


if __name__ == "__main__":
    for filename in sys.argv[1:]:
        path = Path(filename)
        print(json.dumps({"profile": path.name, **counts(path)}))
