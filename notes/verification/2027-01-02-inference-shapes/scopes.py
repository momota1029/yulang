"""Group self Ir only. Inlined code remains charged to its callers."""
from collections import Counter
import csv
from pathlib import Path
import re
import sys

p = Path(sys.argv[1])
variant = sys.argv[2]
prefix = "yu_core::effect::nominal::syntax::script::rows::"


def read(side):
    groups = Counter()
    for line in (p / f"{side}.self").read_text().splitlines():
        m = re.match(r"\s*([0-9,]+)\s+\?\?\?:<" + prefix + r"shape::Classes(?:<&.*?>)?>::(\w+)", line)
        if m:
            name = m[2]
            if name in ["merge_roots", "merge_heads", "merge"]:
                name = "merge"
            groups[name] += int(m[1].replace(",", ""))
    assert {"merge", "acyclic", "close"} <= groups.keys()
    return groups


a, b = read("before"), read(variant)
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(["symbol", "before", variant, "delta"])
for name in sorted(a.keys() | b.keys()):
    out.writerow([name, a[name], b[name], b[name]-a[name]])
out.writerow(["sum", a.total(), b.total(), b.total()-a.total()])

# Compare actual entries to the count of known heads, including the
# borrowed representation in join probes and calls from list readers.
if variant == "split":
    counts = Counter()
    with (p / "split.cg").open() as lines:
        for line in lines:
            if not line.startswith(f"cfn=<{prefix}shape::Classes"):
                continue
            method = line.rstrip().split("::")[-1]
            if method in {"merge_heads", "acyclic"}:
                calls = next(lines)
                assert calls.startswith("calls=")
                counts[method] += int(calls.split()[0][6:])
    with Path(__file__).with_name("totals.csv").open() as f:
        expected = {r["event"]: int(r["first_check"]) for r in csv.DictReader(f)}
    for method, key in (("merge_heads", "known_known"), ("acyclic", "checks")):
        print(method, counts[method], "expected", expected[key], file=sys.stderr)
        assert counts[method] == expected[key]
