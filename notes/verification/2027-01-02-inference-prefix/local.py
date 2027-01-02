"""Reduce paired table times to milliseconds per 44 cuts."""
from pathlib import Path
from statistics import median
import csv
import sys
from compare import save

folder=Path(sys.argv[1])
with (folder/"local.csv").open() as f:
    raw=list(csv.DictReader(f))
assert len(raw)==16
measurements={(int(r["pair"]),r["warm"],r["delta"]):r for r in raw}
assert len(measurements)==16
result=[]
for stage,flag in (("record","false"),("replay","true")):
    for metric in ("thread_ns","elapsed_ns"):
        def sample(i,mode):
            r=measurements[i,flag,mode]
            assert int(r["repeats"])==32
            return int(r[metric])/32e6
        a,b=([sample(i,m) for i in (1,2,3)] for m in ("false","true"))
        row=dict(stage=stage,metric=metric.removesuffix("_ns")+"_ms")
        for name,times in (("guard",a),("delta",b),("change_pct",[(y/x-1)*100 for x,y in zip(a,b)])):
            for tag,stat in (("median",median),("min",min),("max",max)):
                row[name+"_"+tag]=round(stat(times),5)
        result.append(row)
save(folder/"local-summary.csv",result)
