"""Check each execution and print medians of the three timed trials."""
import csv
from pathlib import Path
from statistics import median
import sys

pdfs = {}
for name in sys.argv[1:]:
    file = Path(name)
    with file.open() as f:
        rows = list(csv.DictReader(f))
    custom = file.stem == "custom"
    bundled = file.stem == "embedded"
    assert len(rows) == {"primary":64, "secondary":48, "embedded":16, "custom":48}[file.stem]

    def ms(group):
        ns = [int(r["wall_ns"])/1e6 for r in group]
        return f"{median(ns):.2f} ({min(ns):.2f}〜{max(ns):.2f})"

    def field(group, key="wall_ns"):
        return median(int(r[key]) for r in group)

    def select(case, mode, version):
        group = [r for r in rows if (r["case"],r["mode"],r["version"]) == (case,mode,version)]
        assert sorted(r["trial"] for r in group) == list("0123")
        assert len({r["cache_bytes"] for r in group}) == 1
        for r in group:
            if mode != "cli":
                key = (custom, case, mode=="edit")
                assert pdfs.setdefault(key,r["pdf_sha256"]) == r["pdf_sha256"]
        return [r for r in group if r["trial"] != "0"]

    print(file.stem)
    for case in ["paper", "math"]:
        labels = {"off":"保存無効","cold":"初回" if bundled else "初回保存","same":"再起動","edit":"改題"}
        for mode, caption in labels.items():
            if not any(r["mode"] == mode for r in rows):
                continue
            a,b = (select(case, mode, v) for v in ["before","after"])
            rate = (1 - field(b)/field(a))*100
            extra = " | ".join(f"{field(a,k)/unit:.1f} → {field(b,k)/unit:.1f}"
                                for k,unit in [("cpu_ns",1e6),("rss_kib",1024)])
            print(f"| {case} | {caption} | {ms(a)} | {ms(b)} | {rate:.1f}% | {extra} |")
        if file.stem == "primary":
            for engine in ["typst","pdflatex"]:
                a = select(case,"cli",engine)
                print(f"| {case} | {engine} | {ms(a)} | {a[0]['pages']} |")
