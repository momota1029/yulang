"""Reconcile file timers, aggregate exclusive time, and check history lifetimes."""
from collections import Counter
import csv
from pathlib import Path
from statistics import median
import sys

from compare import modes, noisy, order

p = Path(sys.argv[1])
previous = Path(__file__).resolve().parent.parent / "2027-01-02-inference-boundary"


def read(file):
    with (p/file).open() as f:
        return list(csv.DictReader(f))


def write(file, rows):
    with (p/file).open("w") as f:
        out = csv.DictWriter(f, list(rows[0]), lineterminator="\n")
        out.writeheader()
        out.writerows(rows)


def unpack():
    rows, outcomes = [], []
    i = -1
    for line in (p/"profile.log").read_text().splitlines():
        kind,*a = line.split()
        if kind=="wall":
            assert i<0 or left==0
            i+=1
            run, file = divmod(i,43)
            left=int(a[0])
        elif kind=="time":
            zone, task, part, count, ns = a
            rows.append(dict(run=run,file=file,zone=zone,task=task,part=part,count=count,ns=ns))
            left-=int(ns)
        else:
            assert kind=="hole"
            mask,count,ns=map(int,a)
            outcomes.append(dict(run=run,file=file,mask=mask,count=count,ns=ns))
    assert left==0
    write("times.csv",rows)
    write("holes.csv",outcomes)


def stats(values,unit):
    return {f"{unit}_{k}":round(f(values),4) for k,f in
            (("median",median),("min",min),("max",max))}


def summarize():
    rows=read("time.csv")
    n=6 if noisy(rows) else 4
    assert len(rows)==43*len(modes)*n
    elapsed={}
    cpu={}
    for i,r in enumerate(rows):
        j,turn=divmod(i,3)
        run,file=divmod(j,43)
        m=order(run,file)[turn]
        assert (int(r["run"]),int(r["file"]),int(r["turn"]),r["mode"])==(run,file,turn,m)
        elapsed[run,file,m]=int(r["elapsed_ns"])
        cpu[run,file,m]=int(r["thread_ns"])
    wall=Counter()
    total=Counter()
    count=Counter()
    holes=Counter()
    # Every row belongs to one bin on each independent axis.
    for r in read("times.csv"):
        run,file=int(r["run"]),int(r["file"])
        z,t,d=r["zone"],r["task"],r["part"]
        ns,c=int(r["ns"]),int(r["count"])
        wall[run,file]+=ns
        if t=="Hole" and d=="Other":
            holes[run,file]+=c
        for axis,key in (("zone",z),("task",t),("part",d),("zone-task",z+"."+t),("task-part",t+"."+d)):
            total[axis,key,run,file]+=ns
            count[axis,key,run,file]+=c
    assert set(wall)=={(j,i) for j in range(n) for i in range(43)}
    assert all(0<ns<=elapsed[j,i,"meter"] for (j,i),ns in wall.items())
    masks=Counter()
    by_ns=Counter()
    by_n=Counter()
    for r in read("holes.csv"):
        j,i,b=int(r["run"]),int(r["file"]),int(r["mask"])
        masks[j,i]+=int(r["count"])
        by_ns[j,b]+=int(r["ns"])
        by_n[j,b]+=int(r["count"])
    assert holes==masks
    # A different control flow in the measured runs would invalidate fixed counts.
    for k in set((a,b,i) for a,b,j,i in count):
        a,b,i=k
        assert len({count[a,b,j,i] for j in range(1,n)})==1, k
    groups={"all":range(43),"large":range(3),"rest":range(3,43),
            "stationarity":[0],"regression":[1],"pcatools":[2]}
    summary=[]
    phases=[]
    details=[]
    both=[("first",[0]),("warm",range(1,n))]
    keys=sorted({(a,b) for a,b,j,i in total})
    for label,files in groups.items():
        for sample,runs in both:
            for metric,cost in [("elapsed",elapsed),("thread",cpu)]:
                for m,base in [("main","main"),("split","main"),("meter","split")]:
                    def sums(mode):
                        return [sum(cost[j,i,mode] for i in files)/1e6 for j in runs]
                    values=sums(m)
                    pct=[100*(x/y-1) for x,y in zip(values,sums(base))]
                    summary.append(dict(group=label,sample=sample,metric=metric,mode=m,base=base,
                        n=len(runs),**stats(values,"ms"),**stats(pct,"pct")))
            for axis,key in keys:
                if label!="all" and "-" in axis:
                    continue
                sums=[sum(total[axis,key,j,i] for i in files) for j in runs]
                if not any(sums):
                    continue
                pct=[100*x/sum(wall[j,i] for i in files) for j,x in zip(runs,sums)]
                calls=sum(count[axis,key,runs[0],i] for i in files)
                entry=dict(group=label,sample=sample,axis=axis,key=key,starts=calls,
                           **stats([v/1e6 for v in sums],"ms"),**stats(pct,"pct"))
                (phases if label=="all" and "-" not in axis else details).append(entry)
    write("summary.csv",summary)
    write("phases.csv",phases)
    write("groups.csv",details)
    outcomes=[]
    for sample,runs in both:
        for b in range(8):
            if not any(by_n[j,b] for j in runs):
                continue
            outcomes.append(dict(sample=sample,mask=b,published=b&1,missed=(b>>1)&1,waiting=b>>2,
                count=by_n[runs[0],b],**stats([by_ns[j,b]/1e6 for j in runs],"ms")))
    write("outcomes.csv",outcomes)


def slices():
    data=read("times.csv")
    groups={"binding-expr":lambda r:r["zone"] in ("Binding","Expression"),
            "expand-in-binding-expr":lambda r:r["zone"] in ("Binding","Expression") and r["part"]=="Expand",
            "delayed":lambda r:r["zone"] in ("Cut","Tail"),
            "compare-guard-restore":lambda r:r["task"] in ("Compare","Guard","Restore"),
            "defaults-inner":lambda r:r["part"] in ("Defaults","Inner")}
    alloc=read("control.csv")
    corpus=[r for r in read("memory.csv") if r["phase"]=="corpus"]
    assert [(r["run"],r["file"]) for r in alloc]==[(r["run"],r["file"]) for r in corpus]
    with (previous/"split-alloc.csv").open() as f:
        names=[r["case"] for r in csv.DictReader(f)][:43]
    totals=Counter()
    cost=Counter()
    count=Counter()
    for r in data:
        j,i,v=int(r["run"]),int(r["file"]),int(r["ns"])
        totals[j]+=v
        for label,fn in groups.items():
            if fn(r):
                cost[j,label]+=v
        if r["part"]=="Expand":
            cost[j,i]+=v
            count[j,i]+=int(r["count"])
    out=[]
    for sample,runs in [("first",[0]),("warm",sorted(set(totals)-{0}))]:
        for k in [*groups,*range(43)]:
            ms=[cost[j,k]/1e6 for j in runs]
            pct=[100*cost[j,k]/totals[j] for j in runs]
            isfile=isinstance(k,int)
            out.append(dict(sample=sample,slice="expand" if isfile else k,
                file=k if isfile else "",name=names[k] if isfile else "",
                calls=count[runs[0],k] if isfile else "",**stats(ms,"ms"),**stats(pct,"pct")))
    write("slices.csv",out)


def memory():
    lines=(p/"checks.txt").read_text().splitlines()
    assert len(lines)==2 and set(lines)<=set((previous/"checks.txt").read_text().splitlines())
    seen=read("watch.csv")
    assert len(seen)==16
    for tag in ("stats","bioc"):
        series={r["stage"].split("-")[1]:r for r in seen if r["stage"].startswith(tag+"-")}
        assert set(series)==set("initial repeat second third clear new release end".split())
        for key,r in series.items():
            assert int(r["total"])>0
            assert int(r["saved"])==int(key not in ("third","clear","end"))
            assert int(r["books"])==int(key in ("initial","repeat","second","new"))
            assert int(r["live"])==int(r["total"])*int(r["books"])
    stream=read("threads.csv")
    for j in ("0","1"):
        batch=[r for r in stream if r["thread"]==j]
        assert [int(r["file"]) for r in batch]==[-1,-1]+[0,1,2]*3+[0,2,43]*2+[0,1,2]*2+[-1,-1]
        assert batch[-2]["phase"]=="clear" and batch[-1]["phase"]=="joined"
    data=read("memory.csv")
    for phase,n in {"steady":15,"release":6,"rebuild":9,"rotate":12,"pad":6,"entry":3,"reset":6}.items():
        assert sum(r["phase"]==phase for r in data)==n
    for i,r in enumerate(data):
        if r["phase"] in ("release","reset","entry","end"):
            assert int(data[i-1]["live"])-int(r["live"])==int(r["dropped"])+int(r["last_root"])
        if r["phase"]=="release":
            suffix="2" if r["file"]=="1" else ""
            assert int(data[i-1]["answers"+suffix])>0 and r["answers"+suffix]=="0"
            assert r["heads"+suffix]==data[i-1]["heads"+suffix]
        if r["phase"]=="reset":
            assert r["heads"]==r["heads2"]=="0"
    pad=[r for r in data if r["phase"]=="pad" and r["file"]=="1"]
    assert [int(r["root"]) for r in pad]==[522,522+(1<<20)+3,522]
    assert [int(r["file"]) for r in data if r["phase"]=="corpus"]==list(range(43))*2


if __name__=="__main__":
    if (p/"profile.log").exists():
        unpack()
    summarize()
    slices()
    memory()
