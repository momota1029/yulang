"""Check raw CSVs, then report per case counts and all paired wall observations."""
from collections import Counter, defaultdict
import csv
from pathlib import Path
from statistics import median
import sys

root = Path(sys.argv[1])


def table(name):
    with (root / (name + ".csv")).open() as f:
        rows = list(csv.DictReader(f))
    assert rows and all(None not in row and None not in row.values() for row in rows)
    return rows


for name in ("before", "after"):
    counts = defaultdict(Counter)
    for r in table(name):
        group = counts[r["case"]]
        fields = {k: int(v) for k, v in r.items() if k not in ("case", "pc", "slot", "kind", "width")}
        assert fields["total"] % int(r["width"]) == 0
        assert fields["always_unused"] <= fields["unused"] <= fields["total"]
        assert fields["restored"] <= fields["saved"] <= fields["cloned"]
        group.update(fields)
    for case, group in sorted(counts.items()):
        print(name, case, dict(group))
    for r in table(name + "-links"):
        assert 0 < int(r["transfers"]) <= counts[r["case"]]["total"]

for name, key, value in (("counts", "group", "Ir"), ("edges", "symbol", "inclusive_Ir")):
    by_key = defaultdict(dict)
    for r in table(name):
        if r[key] in ("total", "callback", "selection_copy", "copy_scalar", "prepare_block", "run_session"):
            by_key[r["case"], r[key]][r["version"]] = int(r[value])
    for k, pair in sorted(by_key.items()):
        old, new = pair["before"], pair["after"]
        print(*k, old, new, f"{100*(1-new/old):+.2f}%")

sizes = table("records")
assert len(sizes) == 6
print("record savings in bytes", [int(r["before_bytes"]) - int(r["after_bytes"]) for r in sizes])
digests = {}
pooled = defaultdict(list)
for name in ("vm", "reverse", "batch", "long", "from-before", "from-after", "wall", "extended"):
    if not (root / (name + ".csv")).exists():
        continue
    groups = defaultdict(lambda: defaultdict(dict))
    for r in table(name):
        case, version, i = r["case"], r["version"], int(r["trial"])
        calls = int(r.get("calls", 1))
        if name in ("wall", "extended"):
            assert int(r["cache_bytes"]) == 0
            if version != "typst":
                assert digests.setdefault(case, r["pdf_sha256"]) == r["pdf_sha256"]
        else:
            assert digests.setdefault((case, calls), r["digest"]) == r["digest"]
        for metric in ("wall_ns", "cpu_ns", "rss_kib"):
            if metric in r:
                divisor = 1024 if metric == "rss_kib" else calls * 1e6
                group = groups[case, metric][version]
                assert i not in group
                group[i] = float(r[metric]) / divisor
    for (case, metric), versions in groups.items():
        last = max(versions["before"])
        for version, data in versions.items():
            assert set(data) == set(range(last + 1))
            vals = [data[i] for i in range(1, last + 1)]
            print(name, case, metric, version, f"{median(vals):.5g} [{min(vals):.5g}, {max(vals):.5g}]")
        rates = [100 * (1 - versions["after"][i]/versions["before"][i]) for i in range(1, last+1)]
        group = "cli" if name in ("wall", "extended") else "worker"
        pooled[group, case, metric].extend(rates)
        if name.startswith("from-"):
            pooled["cpu16", case, metric].extend(rates)
        print("paired", f"{median(rates):+.2f}%", sum(x > 0 for x in rates), "of", last)

for key, rates in sorted(pooled.items()):
    print("combined", *key, f"{median(rates):+.2f}%", sum(x > 0 for x in rates), "of", len(rates))

# Optionally compare the independent instrumented and release runs while
# the scratch directory still exists. All wall trials were checked above.
if len(sys.argv) == 3:
    from hashlib import sha256

    work = Path(sys.argv[2])
    counts = Counter()
    for pattern in ["profile-*/article.pdf", "cg-*/out.pdf", "calls-*/out.pdf", "access-*/*.pdf"]:
        for path in work.glob(pattern):
            case, = [k for k in ["paper", "math"] if k in path.parent.name or k == path.stem]
            assert sha256(path.read_bytes()).hexdigest() == digests[case], path
            counts[case] += 1
    assert counts == Counter(paper=12, math=12)
    for name in ["wall", "extended"]:
        for r in table(name):
            if r["version"] != "typst":
                counts[r["case"]] += 1
    assert counts == Counter(paper=62, math=62)
    print("matching PDFs per input", counts)
