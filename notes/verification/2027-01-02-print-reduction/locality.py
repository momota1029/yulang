"""Count cache references at the accessing instruction, including all unmatched symbols."""
from collections import Counter, defaultdict
import csv
from pathlib import Path
import sys


def group(name):
    if ">::execute_with_roots::" in name and ">::run_with_print_inputs<" in name:
        return "execute_with_roots"
    if name.endswith("::vm::select::literal"):
        return "literal"
    if name.endswith("::vm::Slot>::copy_scalar"):
        return "copy_scalar"
    if name.endswith("::vm::select::Selection>::execute"):
        return "selection"
    return "other"


events = "Ir I1mr ILmr Dr D1mr DLmr Dw D1mw DLmw".split()
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(["version", "group", *events])
for version in sys.argv[2:]:
    table = defaultdict(Counter)
    path = Path(sys.argv[1]) / ("locality-" + version) / "out.cg"
    total = None
    for line in path.read_text().splitlines():
        if line.startswith("events:"):
            assert line.split()[1:] == events
        elif line.startswith("fn="):
            current = group(line[3:])
        elif line and line[0].isdigit():
            table[current].update(dict(zip(events, map(int, line.split()[1:]), strict=True)))
        elif line.startswith("summary:"):
            total = list(map(int, line.split()[1:]))
    assert total == [sum(row[k] for row in table.values()) for k in events]
    out.writerow([version, "total", *total])
    for name, counts in sorted(table.items()):
        out.writerow([version, name, *(counts[k] for k in events)])
