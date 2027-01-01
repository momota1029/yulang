"""Compute before/after changes within each paired measurement, excluding warmups."""
import csv
from pathlib import Path
from statistics import median
import sys

root = Path(sys.argv[1])
pdfs = {}
for group, names, modes in [
    ("標準", ["primary", "secondary", "quiet/primary"], ["cold","same","edit"]),
    ("書式指定", ["custom", "quiet/custom"], ["off","cold","same"]),
    ("配布用", ["embedded"], ["cold"]),
]:
    data = {}
    for name in names:
        with (root / (name + ".csv")).open() as f:
            for r in csv.DictReader(f):
                if r["version"] not in ["before", "after"]:
                    continue
                key = (group == "書式指定",r["case"],r["mode"]=="edit")
                assert pdfs.setdefault(key, r["pdf_sha256"]) == r["pdf_sha256"]
                k = (name,r["case"],r["mode"],int(r["trial"]),r["version"])
                assert k not in data
                data[k] = int(r["wall_ns"])
    for doc in ["paper", "math"]:
        for mode in modes:
            pairs = [(name,doc,mode,i) for name in names for i in [1,2,3]]
            rates = [(1 - data[key+("after",)]/data[key+("before",)])*100 for key in pairs]
            print(f"| {group} | {doc} | {mode} | {median(rates):.1f}% | {sum(r>0 for r in rates)}/{len(rates)} |")
