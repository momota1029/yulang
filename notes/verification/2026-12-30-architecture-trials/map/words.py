"""Measure complete frequency histograms and compare independent checksums."""
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median
from random import Random
import csv, os, subprocess, sys

def run(d,rounds,builds):
    d.mkdir()
    here=Path(__file__).resolve().parent
    (d/"count.ml").write_bytes((here/"count.ml").read_bytes())
    subprocess.check_call(["ocamlopt","-I","+unix","unix.cmxa","count.ml","-o","ordered"],cwd=d)
    rng=Random(241)
    assert len(os.sched_getaffinity(0))==1
    w=csv.writer(sys.stdout,lineterminator="\n")
    w.writerow(["case","process","engine","trial","result","ns"])
    programs={}
    for n,order in [(1,"mixed"),(12,"mixed"),(257,"mixed"),(4096,"mixed"),(4096,"sorted")]:
        name=f"{order}-{n}"
        words=[f"k{i%n:04}"+"x"*(i%n%13) for i in range(4096)]
        if order=="mixed":
            rng.shuffle(words)
        expected=sum(len(k)*v*v for k,v in Counter(words).items())
        text=" ".join(words)
        path=d/(name+".txt")
        path.write_text(text)
        yu=d/(name+".yu")
        yu.write_text(r'''use std::time::*
my less (a: str) (b: str) = a < b
my bump m k = std::data::map::insert m k: case std::data::map::get m k:
    opt::just v -> v+1
    opt::nil -> 1
my f (s: str) = ((s.split " ").fold (std::data::map::empty less) bump).fold 0 \h (k,c) -> h+k.len*c*c
my text = "''' +text+'"\n' + "".join(f"""my a{i} = clock::now()
say: f text
my b{i} = clock::now()
say: b{i}.epoch_nanos - a{i}.epoch_nanos
""" for i in range(6)))
        jobs={k:[v,"run",yu] for k,v in builds.items()}
        jobs["Node"]=["node",here/"count.cjs",path]
        jobs["OCaml"]=[d/"ordered",path]
        for ref in ["Python","py-avl"]:
            jobs[ref]=[sys.executable,"-B",here/"count.py",ref,path]
        programs[name]=expected,jobs
    for i in range(rounds):
        names=list(programs)
        rng.shuffle(names)
        for name in names:
            expected,jobs=programs[name]
            order=list(jobs)
            if i%2: order.reverse()
            for k in order:
                command=jobs[k]
                data=subprocess.check_output(command,timeout=90,text=True,
                    env=dict(os.environ,YUAMI_CACHE="off",YULANG_CACHE="off")).split()
                assert len(data)==12,(k,name,len(data))
                for j in range(6):
                    x,t=map(int,data[j*2:j*2+2])
                    assert x==expected and t>0,(k,name,x,expected)
                    w.writerow([name,i,k,j,x,t])
                sys.stdout.flush()

def report(path):
    data=defaultdict(lambda:defaultdict(list))
    for row in csv.DictReader(path.open()):
        if int(row["trial"])>=2:
            data[row["case"],row["engine"]][row["process"]].append(int(row["ns"])/1e6)
    print("case engine processes median_ms min_ms max_ms")
    for (key,engine),rows in sorted(data.items()):
        ts=list(map(median,rows.values()))
        print(key,engine,len(ts),*(round(z,5) for z in (median(ts),min(ts),max(ts))))

if len(sys.argv)==2:
    report(Path(sys.argv[1]))
else:
    run(Path(sys.argv[1]).resolve(),int(sys.argv[2]),dict(a.split("=",1) for a in sys.argv[3:]))
