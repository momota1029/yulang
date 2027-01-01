"""Medians of paired changes, after dividing each batch by its repetition count."""
from pathlib import Path
from statistics import median
import csv
import sys

root = Path(sys.argv[1])
def table(name):
    with (root / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))

sides = ("control", "graph", "final")
counts = [table(side) for side in sides]
assert all(len(rows) == 47 for rows in counts)
for rows in zip(*counts):
    assert len({(r["case"], r["stage"]) for r in rows}) == 1
for group, select in (("fresh",slice(3)),("suite43",slice(3,46)),("other40",slice(6,46))):
    for field in ("events","units"):
        a,b,c=[sum(int(r[field]) for r in rows[select]) for rows in counts]
        print(group, field, a,b,c, "delta", b-a,c-a, f"{(c/a-1)*100:+.3f}%")

values={}
names=[]
for row in table("samples"):
    name=row["case"]
    if name not in names:
        names.append(name)
    key=row["clock"],int(row["sample"]),name
    assert key not in values
    values[key]=[int(row[s])/int(row["count"])/1e6 for s in sides]
assert len(values)==324 and len(names)==27
for group,cases in [("fresh",names[-3:]),("suite43",names[:20]),("warm3",names[:3]),
                    ("other40",names[3:20]), *((name,[name]) for name in names)]:
    for clock in ("wall_ns","cpu_ns"):
        data=[[sum(values[clock,i,name][j] for name in cases) for i in range(1,6)]
              for j in range(3)]
        result=[]
        for a,b in [(0,1),(0,2),(1,2)]:
            d=[(y/x-1)*100 for x,y in zip(data[a],data[b])]
            result.append(f"{median(d):+.2f} [{min(d):+.2f}, {max(d):+.2f}] {sum(x<0 for x in d)}")
        print(group,clock,*(f"{median(t):.2f}" for t in data),*result,sep=" | ")
