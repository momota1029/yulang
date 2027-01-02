"""Separate the scalar copy loop, its helpers and the cost of dropping slots."""
from collections import Counter
import csv
from pathlib import Path
import sys

d = Path(sys.argv[1])
w = csv.writer(sys.stdout, lineterminator="\n")
w.writerow(["version", "case", "symbol", "Ir"])
prefix = "<yu_core::recursive::branch::vm::select::"
symbols = {
    prefix + "Selection>::execute": "execute",
    prefix + "Source>::transfer": "transfer",
    prefix + "Source>::constant": "constant",
    "core::ptr::drop_glue::<yu_core::recursive::branch::vm::Slot>": "drop_slot",
}
for version in sys.argv[2:]:
    for case in ("math", "paper"):
        counts = Counter()
        key = None
        for line in (d / f"cg-{version}-{case}" / "out.cg").read_text().splitlines():
            if line.startswith("fn="):
                key = symbols.get(line[3:].partition("::<")[0]) if line.startswith("fn="+prefix) else symbols.get(line[3:])
            elif line and line[0].isdigit() and key:
                counts[key] += int(line.split()[1])
        assert counts["execute"] and counts["drop_slot"]
        for name in symbols.values():
            w.writerow([version, case, name, counts[name]])
