"""Check Cachegrind totals and count instructions by non-overlapping symbol groups."""
from collections import Counter
import csv
from pathlib import Path
import sys


def group(name):
    if ">::run_session::<false," in name and "run_with_print_inputs<" in name:
        return "run_session"
    if name.endswith("::vm::select::literal"):
        return "literal"
    if ">::group_selections::" in name:
        return "group_selections"
    if name.endswith("::image::Image>::entry"):
        return "entry"
    if ">::validate_steps::" in name:
        return "validate_steps"
    if name.endswith("::image::Image>::load_print"):
        return "load_print"
    if ">::scalar_stack" in name or ">::scalar_result" in name:
        return "scalar"
    if name.endswith(("::image::Image>::link", "::image::Image>::link_with_types")):
        return "link"
    return "other"


d = Path(sys.argv[1])
columns = ["link", "scalar", "entry", "validate_steps", "load_print",
           "group_selections", "literal", "run_session", "other"]
writer = csv.writer(sys.stdout, lineterminator="\n")
writer.writerow(["version", "case", "total", *columns])
for version in sys.argv[2:]:
    for case in ("paper", "math"):
        counts = Counter()
        total = None
        for line in (d / f"cg-{version}-{case}" / "out.cg").read_text().splitlines():
            if line.startswith("fn="):
                current = group(line[3:])
            elif line.startswith("events:"):
                assert line.split() == ["events:", "Ir"]
            elif line.startswith("summary:"):
                total = int(line.split()[1])
            elif line[0].isdigit():
                counts[current] += int(line.split()[1])
        assert sum(counts.values()) == total and set(counts) <= set(columns)
        writer.writerow([version, case, total, *[counts[k] for k in columns]])
