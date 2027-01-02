"""Account for the bundled headers and print payloads in the checked release builds."""
import csv
from pathlib import Path
import re
import sys

d = Path(sys.argv[1])
logs = Path(sys.argv[2]) if len(sys.argv) > 2 else d


def sizes(version):
    log = (logs / (version + ".log")).read_text()
    parts = re.findall(r"^(standard (?:headers|print) .+) (\d+) bytes$", log, re.M)
    assert len(parts) == len(dict(parts)) == 34
    return {name: int(n) for name, n in parts}


a, b = sizes("before"), sizes("after")
assert a.keys() == b.keys()
rows = csv.writer(sys.stdout, lineterminator="\n")
rows.writerow(["item", "before", "after", "delta"])
for name in sorted(a):
    rows.writerow([name, a[name], b[name], b[name] - a[name]])
for item, x, y in [("bundle", "standard.headers", "after.headers"), ("cli", "before", "after")]:
    n, m = (d / x).stat().st_size, (d / y).stat().st_size
    if item == "bundle":
        assert m - n == sum(b.values()) - sum(a.values())
    rows.writerow([item, n, m, m - n])
