"""Summarize paired timings and check independent executions."""
from collections import Counter, defaultdict
import csv
from hashlib import sha256
from pathlib import Path
from statistics import median
import sys

root = Path(sys.argv[1])


def table(name):
    with (root / (name + ".csv")).open() as f:
        rows = list(csv.DictReader(f))
    assert rows and all(None not in row and None not in row.values() for row in rows)
    return rows


for tag in ("before", "after"):
    sources = defaultdict(Counter)
    for r in table(tag + "-copies"):
        hits = int(r["copies"])
        assert 0 <= int(r["equal"]) <= hits
        src = sources[r["case"]]
        src["all"] += hits
        src["equal"] += int(r["equal"])
        src[r["type"]] += hits
        src[r["file"], r["line"]] += hits
    for case, counts in sorted(sources.items()):
        print(tag, case, dict(counts))
    totals = defaultdict(Counter)
    for r in table(tag + "-sites"):
        assert int(r["width"]) * int(r["executions"]) == int(r["total"])
        assert int(r["restored"]) <= int(r["saved"]) <= int(r["cloned"])
        for k in ("total", "forwarded", "saved", "restored", "unread", "unused"):
            totals[r["case"]][k] += int(r[k])
    for case, counts in sorted(totals.items()):
        assert counts["total"] == sources[case]["select.rs", "364"] + sources[case]["rows.rs", "97"]
        print(tag, case, "selections", dict(counts))

for name, key, metric in [("counts", "group", "Ir"), ("edges", "symbol", "inclusive_Ir")]:
    groups = defaultdict(dict)
    for r in table(name):
        if r[key] in ("total", "selection_copy", "copy_scalar", "prepare_block", "run_session"):
            groups[r["case"],r[key]][r["version"]] = int(r[metric])
    for k, pair in sorted(groups.items()):
        a,b = pair["before"], pair["after"]
        print(metric, *k, a, b, f"{100*(1-b/a):+.2f}%")

sizes = table("records")
assert len(sizes) == 6
print("record savings in bytes", [int(r["before_bytes"]) - int(r["after_bytes"]) for r in sizes])
digest = {}
pdfs = Counter()
pooled = defaultdict(lambda: defaultdict(list))
for name in ("wall", "extended", "pilot", "long", "from-before", "from-after", "prose-before", "prose-after"):
    cli = name in ("wall", "extended")
    for r in table(name):
        case, version, i = r["case"], r["version"], int(r["trial"])
        calls = int(r.get("calls", 1))
        if cli:
            assert int(r["cache_bytes"]) == 0
            if version != "typst":
                assert digest.setdefault(case, r["pdf_sha256"]) == r["pdf_sha256"]
                pdfs[case] += 1
        else:
            assert digest.setdefault((case, calls), r["digest"]) == r["digest"]
        for metric in ("wall_ns", "cpu_ns", "rss_kib"):
            if i and metric in r:
                value = int(r[metric]) / (1024 if metric == "rss_kib" else calls * 1e6)
                group = "cli" if cli else "worker" if name.startswith("from-") else name
                if name.startswith("prose-"):
                    group = "prose-other-core"
                pooled[group,case,metric][version].append((name,i,value))

for k, versions in sorted(pooled.items()):
    a, b = versions["before"], versions["after"]
    assert [x[:2] for x in a] == [x[:2] for x in b]
    rates = [100 * (1-y[2]/x[2]) for x,y in zip(a,b,strict=True)]
    words = []
    for name, data in versions.items():
        xs = [r[2] for r in data]
        words += [name, f"{median(xs):.5g} [{min(xs):.5g}, {max(xs):.5g}]"]
    print(*k, *words, f"{median(rates):+.2f}%", sum(r>0 for r in rates), "of", len(rates))
assert pdfs == Counter(math=42, paper=42)

if len(sys.argv) == 3:
    d = Path(sys.argv[2])
    for pattern in ["profile-*/article.pdf", "cg-*/out.pdf", "calls-*/out.pdf", "access-*/*.pdf"]:
        for path in d.glob(pattern):
            case, = [k for k in ["paper", "math"] if k in path.parent.name or k == path.stem]
            assert sha256(path.read_bytes()).hexdigest() == digest[case], path
            pdfs[case] += 1
    assert pdfs == Counter(math=54, paper=54)
    print("matching PDFs per input", pdfs)
