"""Keep per-case timings, then summarize changes within each pair."""
from pathlib import Path
from statistics import median
from csv import DictReader, DictWriter
import sys


def write(path, rows):
    with path.open("w") as f:
        out = DictWriter(f, rows[0].keys(), lineterminator="\n")
        out.writeheader()
        out.writerows(rows)


def read(folder):
    out = []
    for i in (1,2,3):
        for mode in ("base","guard"):
            name = folder/(mode+str(i))
            peak, runtime = name.with_suffix(".mem").read_text().split()
            for line in name.with_suffix(".out").read_text().splitlines():
                case, p, file, cpu, elapsed = line.split()
                assert case == "CASE"
                out.append(dict(pair=i, mode=mode, pass_id=p, file=file, cpu=cpu,
                                elapsed=elapsed, peak_kib=peak, runtime=runtime))
    write(folder/"time.csv",out)


def stats(values):
    return [round(f(values),4) for f in (median,min,max)]


def summarize(folder):
    with (folder/"time.csv").open() as f:
        rows = list(DictReader(f))
    samples = {(int(r["pair"]),r["mode"],int(r["pass_id"]),int(r["file"])):r for r in rows}
    assert len(samples)==len(rows)==3*2*2*43
    summary = []
    for p in (1,2):
        for part,ids in (("all",range(43)), ("large",range(3)), ("rest",range(3,43)),
                         ("stationarity",[0]),("regression",[1]),("pcatools",[2])):
            for metric in ("elapsed","cpu","peak_kib"):
                if metric=="peak_kib" and (p!=1 or part!="all"):
                    continue
                def total(i,name):
                    if metric=="peak_kib":
                        return int(samples[i,name,1,0][metric])
                    return sum(int(samples[i,name,p,k][metric]) for k in ids)/1e6
                a,b = ([total(i,name) for i in (1,2,3)] for name in ("base","guard"))
                row = dict(pass_id=0 if metric=="peak_kib" else p,part=part,metric=metric)
                for label, values in (("base",a),("guard",b),("change_pct",[(y/x-1)*100 for x,y in zip(a,b)])):
                    for suffix,n in zip(("","_min","_max"),stats(values)):
                        row[label+suffix]=n
                summary.append(row)
    write(folder/"summary.csv",summary)
    mem=[]
    names=None
    for mode in ("base","guard"):
        with (folder/f"{mode}-alloc.csv").open() as f:
            records=list(DictReader(f))
        assert len(records)==86
        series=[r["case"] for r in records]
        assert series[:43]==series[43:] and series[:3]==["stationarity","regression","pcatools"]
        assert names is None or names==series
        names=series
        for p in (1,2):
            batch=records[43*(p-1):43*p]
            mem.append(dict(mode=mode, pass_id=p, events=sum(int(r["events"]) for r in batch),
                            bytes=sum(int(r["units"]) for r in batch),live=int(batch[-1]["live_delta"])))
    write(folder/"allocation.csv",mem)


if __name__=="__main__":
    folder = Path(sys.argv[1])
    if (folder/"base1.out").exists():
        read(folder)
    summarize(folder)
