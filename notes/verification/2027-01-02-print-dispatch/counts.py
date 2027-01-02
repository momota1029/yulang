"""Dynamic instructions and simulated branches for the whole CLI and selected symbols."""
from collections import Counter, defaultdict
import csv
from pathlib import Path
import sys


def group(name):
    if ">::run_session::<false," in name and "run_with_print_inputs<" in name:
        return "run_session"
    if ">::group_selections::" in name:
        return "group_selections"
    if name.endswith("::vm::select::literal"):
        return "literal"
    if name.endswith("::vm::Slot>::copy_scalar"):
        return "copy_scalar"
    if "::vm::select::Guard>" in name or "::vm::select::Assignment>" in name:
        return "assign_or_guard"
    return "other"


d = Path(sys.argv[1])
out = csv.writer(sys.stdout, lineterminator="\n")
events = ["Ir", "Bc", "Bcm", "Bi", "Bim"]
out.writerow(["version", "case", "group", *events])
for version in sys.argv[2:]:
    for case in ("paper", "math"):
        counts = defaultdict(Counter)
        total = None
        for line in (d / f"cg-{version}-{case}" / "out.cg").read_text().splitlines():
            if line.startswith("fn="):
                current = group(line[3:])
            elif line.startswith("events:"):
                assert line.split()[1:] == events, line
            elif line.startswith("summary:"):
                total = list(map(int, line.split()[1:]))
            elif line and line[0].isdigit():
                counts[current].update(dict(zip(events, map(int, line.split()[1:]))))
        assert total == [sum(c[k] for c in counts.values()) for k in events]
        out.writerow([version, case, "total", *total])
        for key in sorted(counts):
            out.writerow([version, case, key, *(counts[key][k] for k in events)])
