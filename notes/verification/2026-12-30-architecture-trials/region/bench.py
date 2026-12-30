"""Primary question: do short pure blocks pay off across loop shapes?"""
from collections import defaultdict
from pathlib import Path
from statistics import median
from random import Random
import csv,os,subprocess,sys

def maze():
    q=[0]
    d={0:0}
    for i in q:
        y,x=divmod(i,80)
        for a,b in [(x+1,y),(x-1,y),(x,y+1),(x,y-1)]:
            j=b*80+a
            if 0<=a<80 and 0<=b<80 and j not in d and j*7919%10>=3:
                d[j]=1+d[i]
                q.append(j)
    return sum(d.values())

def inputs(out,cases,bfs):
    data={}
    raw=bfs.read_text().split("my a0_ =")[0]
    data["bfs"]=raw,"f()",maze()
    data["neighbors"]=raw.replace("my f () =","my deltas = [(1,0),(0-1,0),(0,1),(0,0-1)]\nmy f () =").replace(
        "in [(1,0),(0-1,0),(0,1),(0,0-1)]","in deltas"),"f()",maze()
    for key in ["rect","reverse","order","absent","long","same"]:
        body=(cases/(key+".yu")).read_text().split("say: f ")[0]
        body+="my points = (0..<4096).map \\i -> (std::int::mod i 17, std::int::mod (i*13) 19)\n"
        expected=0
        for i in range(4096):
            u,v=i%17,(i*13)%19
            x,y=u+1,v-1
            valid=0<x<6 and 0<y<10
            if key=="long":x,y=u*37,v+u;valid=2<x<302
            if key=="absent":valid=False
            if key=="same":valid=x==y or x+y==5
            if valid:expected+=x*11+y
        data[key]="use std::time::*\n"+body,"f points",expected
    jobs={}
    for name,(body,call,expected) in data.items():
        path=out/(name+".yu")
        path.write_text(body+"".join(f"""my a{i} = clock::now()
say: {call}
my b{i} = clock::now()
say: b{i}.epoch_nanos - a{i}.epoch_nanos
""" for i in range(6)))
        jobs[name]=(path,expected)
    return jobs

def run(out,cases,bfs,n,engines):
    assert len(os.sched_getaffinity(0))==1
    out.mkdir()
    jobs=inputs(out,cases,bfs)
    rng=Random(239)
    w=csv.writer(sys.stdout,lineterminator="\n")
    w.writerow(["case","process","engine","trial","ns","result"])
    for i in range(n):
        names=list(jobs)
        rng.shuffle(names)
        for name in names:
            path,v=jobs[name]
            for label in (list(engines) if i%2==0 else reversed(engines)):
                raw=subprocess.check_output([engines[label],"run",path],env=dict(os.environ,YUAMI_CACHE="off",YULANG_CACHE="off"),text=True,timeout=60)
                values=list(map(int,raw.splitlines()))
                assert len(values)==12 and values[::2]==[v]*6,(name,label,v,values)
                for j,t in enumerate(values[1::2]):
                    assert t>0
                    w.writerow([name,i,label,j,t,v])
                sys.stdout.flush()

def report(path):
    groups=defaultdict(lambda:defaultdict(lambda:defaultdict(list)))
    for r in csv.DictReader(path.open()):
        if int(r["trial"])>=2:
            groups[r["case"]][r["engine"]][r["process"]].append(int(r["ns"])/1e6)
    for name,group in sorted(groups.items()):
        data={k:[median(z) for _,z in sorted(t.items())] for k,t in group.items()}
        for k,x in data.items():
            print(name,k,len(x),*(round(v,5) for v in (median(x),min(x),max(x))))
        if "slice" in data:
            v=[x/y for x,y in zip(data["base"],data["slice"],strict=True)]
            print(name,"paired",round(median(v),4),sum(r>1 for r in v))
if len(sys.argv)==2:
    report(Path(sys.argv[1]))
else:
    run(*map(Path,sys.argv[1:4]),int(sys.argv[4]),dict(a.split("=",1) for a in sys.argv[5:]))
