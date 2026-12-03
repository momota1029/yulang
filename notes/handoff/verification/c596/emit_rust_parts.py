#!/usr/bin/env python3
"""Convert original production CST group and raw range logs to Lean data."""
import json, sys
from pathlib import Path
tape, raw = (Path(p).read_text().splitlines() for p in sys.argv[1:])
raws = {}
for line in raw:
    if line.startswith("RAW\t"):
        _,f,i,site,rs,re = line.split("\t")
        assert (f,i,site) not in raws
        raws[(f,i,site)] = (rs,re)
entries = []
for line in tape:
    if not line.startswith("PART\t"):
        continue
    _,f,i,owner,oa,ob,site,kind,parent,ca,cb,a,b,token = line.split("\t")
    rs,re = raws.pop((f,i,site))
    entries.append(f'  ({json.dumps(f)}, (⟨{i}, .{owner}, ⟨{oa},{ob}⟩, .{site}, .{kind}, .{parent}, '
        f'⟨{ca},{cb}⟩, ⟨{a},{b}⟩, {json.dumps(token,ensure_ascii=False)}⟩, ⟨{rs},{re}⟩))')
assert not raws
print('''import Yulang.GeneralDeclarativeI65I74SurfaceA2S1File596

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA1Goal570 (Span)

/-- Independent Rust parser observations, including original physical
parent, ownership, and untrimmed raw ranges. -/
def rustParts : List (String × (Mark × Span)) :=
[
''' + ",\n".join(entries) + "\n]\n\nend Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596")
