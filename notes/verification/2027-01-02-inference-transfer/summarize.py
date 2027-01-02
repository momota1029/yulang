"""One warm-up pair followed by alternating measured pairs per input."""
from collections import defaultdict
from pathlib import Path
from statistics import median
import csv
import sys

def summarize(path):
    groups = defaultdict(dict)
    with path.open() as f:
        for r in csv.DictReader(f):
            name = r.pop("name")
            r = {k:int(v) for k,v in r.items()}
            key = name, r["n"]
            assert (r['pair'],r['helper']) not in groups[key]
            groups[key][r["pair"],r["helper"]] = r
    sizes = (2,4,8,16,32) if path.stem.startswith("mid-") else (1,64)
    assert set(groups) == {(name,n) for name in ("algebra","branches","long","tuples")
                          for n in sizes}
    for (name,n),runs in groups.items():
        measured = defaultdict(list)
        assert len(runs) == 8
        for i in range(4):
            a,b = runs[i,0],runs[i,1]
            assert a["repeat"] == b["repeat"] == {1:512,64:32}.get(n,1024//n)
            assert 0 < b["service"] <= b["elapsed"]
            assert 0 < b["wait"] + b["publish"] <= b["elapsed"]
            assert a["wait"]==a["service"]==a["publish"]==0
            if i==0:
                continue
            unit = a["repeat"]*1000
            for field in ("elapsed","cpu"):
                measured["base_"+field].append(a[field]/unit)
                measured["pair_"+field].append(b[field]/unit)
                measured[field+"_pct"].append((b[field]/a[field]-1)*100)
            measured["delta"].append((b["elapsed"]-a["elapsed"])/unit)
            for field in ("service","wait","publish"):
                measured[field].append(b[field]/unit)
        out = dict(name=name,n=n)
        for k,values in measured.items():
            for label,agg in (("",median),("_min",min),("_max",max)):
                out[k+label]=round(agg(values),3)
        yield out

if __name__=="__main__":
    path = Path(sys.argv[1])
    rows = list(summarize(path))
    with path.with_name(path.stem+"-summary.csv").open("w") as f:
        writer=csv.DictWriter(f,rows[0].keys(),lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
