"""Count the sampled PC once. DWARF could not recover all callers on this build."""
from collections import Counter
import csv
import os
from pathlib import Path
import re
import subprocess
import sys

d = Path(sys.argv[1]).resolve()
os.environ["DEBUGINFOD_URLS"] = ""
rows = csv.writer(sys.stdout, lineterminator="\n")
rows.writerow(["version", "case", "total", "samples", "symbol"])
for version in sys.argv[2:]:
    for case in ("paper", "math"):
        counts = Counter()
        for trial in range(3):
            root = d / f"profile-{version}-{case}-{trial}"
            command = ["perf", "script", "--no-inline", "-G", "-i", root / "perf.data",
                       "-F", "time,ip,sym,dso"]
            raw = subprocess.check_output(command, text=True)
            for line in raw.splitlines():
                frame = re.fullmatch(r"\s*\d+\.\d+:\s+[a-f0-9]+\s+(.+?) \((.*)\)\s*", line)
                assert frame, line
                name, lib = frame.groups()
                if name == "[unknown]":
                    name = Path(lib).name or name
                counts[name] += 1
        for name, count in counts.most_common():
            if count >= 3:
                rows.writerow([version, case, counts.total(), count, name])
