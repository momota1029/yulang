"""Reuse the 43-file schedule. Keep one independent history per executable."""
import csv
from pathlib import Path
from statistics import median
import subprocess
import sys

modes=("before","after")


def read(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def write(path,rows):
    with path.open("w") as f:
        out=csv.DictWriter(f,rows[0].keys(),lineterminator="\n")
        out.writeheader()
        out.writerows(rows)


def measure(p,cpu):
    workers={}
    try:
        for mode in modes:
            worker=subprocess.Popen(["taskset","-c",cpu,p/"single"/mode],
                stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
            workers[mode]=worker
            assert worker.stdout.readline().strip()=="ready"
        with (p/"time.csv").open("w") as f:
            log=csv.writer(f,lineterminator="\n")
            log.writerow(("run","file","turn","mode","thread_ns","elapsed_ns"))
            for run in range(4):
                for file in range(43):
                    order=modes if (run+file)%2==0 else modes[::-1]
                    for turn,mode in enumerate(order):
                        w=workers[mode]
                        print(file,1,file=w.stdin,flush=True)
                        thread,wall=map(int,w.stdout.readline().split())
                        log.writerow((run,file,turn,mode,thread,wall))
                f.flush()
                print("finished",run,flush=True)
        for w in workers.values():
            w.stdin.close()
            assert w.wait(timeout=10)==0
    finally:
        for w in workers.values():
            if w.poll() is None:
                w.kill()
            w.wait()


def summarize(p):
    parts={"all":range(43),"large":range(3),"rest":range(3,43),
           "stationarity":[0],"regression":[1],"pcatools":[2]}
    mem=[]
    names=None
    for mode in ("base",*modes):
        rows=read(p/f"{mode}-alloc.csv")
        cases=[r["case"] for r in rows]
        assert len(rows)==86 and cases[:43]==cases[43:]
        assert names is None or names==cases
        assert cases[:3]==["stationarity","regression","pcatools"]
        names=cases
        for j in (0,1):
            batch=rows[43*j:43*j+43]
            for part,ids in parts.items():
                mem.append(dict(mode=mode,run=j,part=part,
                    count=sum(int(batch[i]["events"]) for i in ids),
                    bytes=sum(int(batch[i]["units"]) for i in ids),
                    live_after=int(batch[ids[-1]]["live_delta"])))
    write(p/"allocation.csv",mem)

    raw=read(p/"time.csv")
    data={(int(r["run"]),int(r["file"]),r["mode"]):r for r in raw}
    assert len(data)==len(raw)==2*4*43
    for (j,i,m),r in data.items():
        assert modes[int(r["turn"]) ^ ((i+j)%2)]==m
    result=[]
    for part,ids in parts.items():
        for metric in ("thread_ns","elapsed_ns"):
            def totals(mode):
                return [sum(int(data[j,i,mode][metric]) for i in ids)/1e6 for j in range(4)]
            a,b=map(totals,modes)
            row=dict(part=part,metric=metric.removesuffix("_ns")+"_ms")
            for label,ts in (("before",a),("after",b),("change_pct",[(y/x-1)*100 for x,y in zip(a,b)])):
                row[label+"_first"]=round(ts[0],4)
                for tag,fn in (("median",median),("min",min),("max",max)):
                    row[label+"_"+tag]=round(fn(ts[1:]),4)
            result.append(row)
    write(p/"summary.csv",result)

    profiles=[]
    for mode in ("before-forward","before-reverse","after-forward"):
        values=read(p/(mode+".csv"))
        record={(r["part"],r["name"]):int(r["amount"]) for r in values}
        assert len(record)==len(values)
        assert record["live","retained"]-record["live","after"]==record["live","removed"]
        assert sum(n for (part,_),n in record.items() if part=="freed")==record["live","removed"]
        profiles.append(record)
    merged=[]
    for part,key in profiles[0]:
        a,b,c=(r[part,key] for r in profiles)
        merged.append(dict(part=part,name=key,before=a,reverse=b,after=c,after_minus_before=c-a))
    write(p/"release.csv",merged)


if __name__=="__main__":
    p=Path(sys.argv[1])
    if len(sys.argv)>2:
        measure(p,sys.argv[2])
    summarize(p)
