"""Recheck the second diagnostic and attribute the same measured spans to it."""
from collections import defaultdict
from pathlib import Path
import shutil
import sys
from analyze import read, analyze
from collect import write
from timing import summarize

p = Path(sys.argv[1])
fold = p/"fold"
fold.mkdir(exist_ok=True)
for name in ("origins","paths","events","streams","runs","time","costs"):
    shutil.copyfile(p/f"{name}.csv", fold/f"{name}.csv")
shutil.copyfile(p/"fold-visits.csv",fold/"visits.csv")
analyze(fold)
summarize(fold)
for name in ("counts","summary","sources"):
    shutil.copyfile(fold/f"{name}.csv",p/f"fold-{name}.csv")
affected = defaultdict(list)
for before, after in zip(read(p,"visits"), read(fold,"visits"), strict=True):
    assert all(before[k]==after[k] for k in before
               if k not in ("unknown","failures","external","internal","residual","calls"))
    if before["eligible"]=="1" and before["unknown"]!="0":
        key = before["module"], int(before["start"]), int(before["end"])
        affected[key].append((int(before["unknown"]),int(after["unknown"]),int(after["external"])))
assert len(affected)==10
rows = []
for (module, start, end), batch in sorted(affected.items()):
    rows.append((module,start,end,len(batch),*(sum(x) for x in zip(*batch))))
write(p/"unindexed.csv","module start end visits before after external",rows)
