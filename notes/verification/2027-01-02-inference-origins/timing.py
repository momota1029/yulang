"""Sum measured intervals, with nested solve times counted once."""
from pathlib import Path
from statistics import median
from ast import literal_eval
import sys
from analyze import read
from collect import write


def collect(p):
    rows = []
    for line in (p/"cost.log").read_text().splitlines():
        op, a, b, c = line.split(" ", 3)
        if op == "measure":
            run, file, mode = a,b,c
        else:
            assert op == "cost" and mode == "clock"
            owners, times = zip(*literal_eval(c), strict=True)
            rows.append((run,file,a,b," ".join(map(str,owners))," ".join(map(str,times))))
    write(p/"costs.csv", "run file step interval_ns owners components_ns", rows)


def summarize(p):
    totals = {}
    for row in read(p, "time"):
        run, file, turn = (int(row[k]) for k in ("run","file","turn"))
        mode = row["mode"]
        assert mode == ("off", "clock")[(run+file+turn)%2]
        assert (run,file,mode) not in totals
        totals[run,file,mode] = int(row["elapsed_ns"])
    assert set(totals) == {(r,i,m) for r in range(4) for i in range(43) for m in ("off","clock")}
    observed = read(p,"observed")
    visits = {(r["run"],r["visit"]):r for r in read(p,"visits")}
    costs = {}
    for row in read(p, "costs"):
        r, f, step = (int(row[k]) for k in ("run","file","step"))
        assert step == (10 if f==2 else 43)
        total = int(row["interval_ns"])
        times = list(map(int,row["components_ns"].split()))
        assert len(times)>0 and sum(times) <= total <= totals[r,f,"clock"]
        # --check checks both modes. Use round two's non-exported visits.
        items = [x for x in observed if int(x["run"]) == 6+2*f]
        assert len(items) == len(times) and all(int(x["visit"])==i for i,x in enumerate(items))
        assert row["owners"].split() == [visits[x["run"],x["visit"]]["owner"] for x in items]
        elig = free = immediate = 0
        for x, t in zip(items,times):
            if x["eligible"] == "1":
                elig += t
                if x["possible"] == "1":
                    free += t
                    if x["reason"] == "immediate":
                        immediate += t
        assert (r,f) not in costs
        costs[r,f] = total, sum(times), elig, free, immediate
    assert set(costs) == {(r,i) for r in range(4) for i in range(3) if r>0 or i==1}
    rows = []
    for group, ids in (("all",range(43)),("large",range(3)),("stationarity",[0]),
                       ("regression",[1]),("pcatools",[2])):
        data = []
        for r in range(1,4):
            off, clock = (sum(totals[r,f,m] for f in ids) for m in ("off","clock"))
            numbers = [sum(costs[r,f][k] for f in ids if f<3) for k in range(5)]
            data.append([off/1e6, clock/1e6, 100*(clock/off-1),
                         *(v/1e6 for v in numbers), *(100*v/clock for v in numbers)])
        metrics = ["tail","singles","eligible","possible","immediate"]
        names = ["off_ms","clock_ms","delta_pct"] + [x+"_"+unit for unit in ("ms","pct") for x in metrics]
        for name, values in zip(names, zip(*data), strict=True):
            rows.append((group,name,*(f"{v:.3f}" for v in (median(values),min(values),max(values)))))
    write(p/"summary.csv","part metric median low high",rows)


if __name__ == "__main__":
    p = Path(sys.argv[1])
    if (p/"cost.log").exists():
        collect(p)
    summarize(p)
