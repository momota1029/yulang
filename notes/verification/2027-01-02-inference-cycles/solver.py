"""Largest 12 non-inlined Graph and graph submodule methods in the before worker."""
import csv
from pathlib import Path
import re
import sys

p = Path(sys.argv[1])
prefix = "yu_core::effect::nominal::syntax::script::rows::"


def read(ext):
    counts = {}
    for line in (p / f"before.{ext}").read_text().splitlines():
        m = re.match(r"\s*([0-9,]+)\s+\?\?\?:<" + prefix + r"(graph::[\w:]+)>::(\w+) \[", line)
        if m:
            method = f"{m[2]}::{m[3]}"
            assert method not in counts
            counts[method] = int(m[1].replace(",", ""))
    return counts


own, incl = read("self"), read("ir")
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(["method", "self_ir", "inclusive_ir"])
for name in sorted(own, key=own.get, reverse=True)[:12]:
    out.writerow([name, own[name], incl[name]])
