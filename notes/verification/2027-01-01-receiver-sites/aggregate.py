"""Check named lookups and count repeated decision passes in the same solve_in."""
import csv
from collections import Counter, defaultdict
from pathlib import Path
import sys

base, root, out = map(Path, sys.argv[1:])
reference = {r["case"]: r for r in csv.DictReader((base / "branches.csv").open())}
out.mkdir(exist_ok=True, parents=True)
events = defaultdict(list)
stages = {}
for name in ("", "-extra"):
    for row in csv.DictReader((root / f"stages{name}.csv").open()):
        stages[row["case"],row["stage"]] = row
    key = None
    for line in (root / f"events{name}").read_text().splitlines():
        tag, *values = line.split()
        if tag == "CASE":
            key = values[0]
        elif key is not None:
            events[key].append((tag,values))

def count(data):
    snapshots = [(v[0],int(v[1]),int(v[2])) for tag,v in data if tag == "S"]
    probes = [(v[0],int(v[1]),int(v[2])) for tag,v in data if tag == "P"]
    waves = [(int(v[0]),int(v[1]),int(v[2])) for tag,v in data if tag == "W"]
    named = [(int(v[0]),int(v[1]),int(v[2])) for tag,v in data if tag == "D"]
    selections = [(int(v[0]),int(v[1]),int(v[2]),tag,int(v[3])) for tag,v in data if tag in ("N","C")]
    assert len(set(named)) == len(named)
    seen = set(named)
    assert all((b,w,i) in seen for b,w,i,_,_ in selections)
    with_name = {(b,w) for b,w,i in named}
    picked = {(b,w) for b,w,i,_,_ in selections}
    runs = [(int(v[0]),int(v[1]),*map(int,v[2:])) for tag,v in data if tag == "A"]
    per_wave = Counter((b,w) for b,w,i in named)
    assert len({(b,w) for b,w,*_ in runs}) == len(runs)
    assert all(per_wave[b,w] == r and c <= m <= r <= p and d <= p for b,w,r,p,d,m,c in runs)
    return dict(snapshots=len(snapshots), snapshot_ports=sum(n for _,_,n in snapshots),
                decisions=len(probes), decision_ports=sum(n for _,_,n in probes),
                waves=len(waves), wave_ports=sum(n for _,_,n in waves),
                repeated=sum(w > 1 for b,w,n in waves),
                repeat_ports=sum(n for b,w,n in waves if w > 1),
                with_name=len(with_name), visits=len(named),
                revisits=len(named)-len({(b,i) for b,w,i in named}),
                picked=len(picked),
                nominal=sum(t=="N" for b,w,i,t,a in selections),
                nominal_prior=sum(a for b,w,i,t,a in selections if t=="N"),
                companion=sum(t=="C" for b,w,i,t,a in selections),
                companion_prior=sum(a for b,w,i,t,a in selections if t=="C"),
                tested_waves=len(runs), roots=sum(r[2] for r in runs),
                pairs=sum(r[3] for r in runs), marked_ports=sum(r[4] for r in runs),
                with_others=sum(r[5] for r in runs), changed=sum(r[6] for r in runs))

def stage_check(key, results):
    for stage, label in [("snapshots","snapshots"),("decisions","waves")]:
        row = stages[key,stage]
        assert results[label] == int(row["total"])
        assert results[label[:-1]+"_ports"] == int(row["total_units"])

rows = []
sites = Counter()
for k,data in events.items():
    assert sum(t=="REST" for t,_ in data) == 1
    row = count(data)
    stage_check(k,row)
    for col in ("snapshots","snapshot_ports","decisions","decision_ports"):
        assert row[col] == int(reference[k][col]), (k,col)
    if len(rows) < 43:
        for t,v in data:
            if t in ("P","S"):
                sites[t,v[0].split("script/")[-1],int(v[1])] += 1
    rows.append(dict(case=k,**row))
assert len(rows) == 53 and list(events)[:43] == list(reference)[:43]
with (out / "counts.csv").open("w") as f:
    writer = csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
for lo,hi in [(0,43),(0,3),(3,43),(30,43)]:
    print(lo, hi, {c:sum(r[c] for r in rows[lo:hi]) for c in row})
for key,n in sites.most_common():
    print(*key,n)
