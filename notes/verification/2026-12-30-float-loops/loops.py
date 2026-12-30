"""One left-to-right sum per task, and the corresponding array operations."""
from pathlib import Path
from statistics import median
import csv
import math
import os
import random
import subprocess
import sys

count = 32768
repetitions = 12
warm = 3
# name, Yuami, Python, Node, OCaml, Rust libm, NumPy, R
terms = [
    ("root","x.sqrt","sqrt(x)","Math.sqrt(x)","sqrt x","sqrt(x)","sqrt(x)","sqrt(x)"),
    ("exp","x.exp","exp(x)","Math.exp(x)","exp x","exp(x)","exp(x)","exp(x)"),
    ("ln","x.ln","log(x)","Math.log(x)","log x","log(x)","log(x)","log(x)"),
    ("angle","x.atan2 (x-2.0)","atan2(x,x-2.)","Math.atan2(x,x-2)",
     "atan2 x (x-.2.)","atan2(x,x-2.)","arctan2(x,x-2.)","atan2(x,x-2)"),
    ("trig","x.sin + x.cos","sin(x)+cos(x)","Math.sin(x)+Math.cos(x)",
     "sin x +. cos x","sin(x)+cos(x)","sin(x)+cos(x)","sin(x)+cos(x)"),
    ("power","x.pow 1.5","pow(x,1.5)","Math.pow(x,1.5)","x ** 1.5","pow(x,1.5)","power(x,1.5)","x^1.5")
]

def generate(root):
    root.mkdir()
    yu = ["use std::time::*",f"my inputs = (1..{count}).map: \\i -> 0.0001220703125*i"]
    py = ["from math import atan2, sin, cos, exp, log, pow, sqrt", "from time import perf_counter_ns as now",
          f"xs=[i/8192.0 for i in range(1,{count}+1)]"]
    np = ["from numpy import sqrt, exp, log, sin, cos, power, arctan2, arange",
          "from time import perf_counter_ns as now",f"x=arange(1.,{count+1}.)/8192."]
    js = ["const now=()=>process.hrtime.bigint()",f"const xs=Float64Array.from({{length:{count}}}, (_,i)=>(i+1)/8192)"]
    ml = [f"let xs=Array.init {count} (fun i-> float_of_int(i+1) /. 8192.)"]
    rust = ["use std::{hint::black_box, time::Instant};", "use libm::{atan2,sin,cos,exp,log,pow,sqrt};",
            "fn main(){",f"let xs:Vec<_>=(1..={count}).map(|i| i as f64/8192.).collect();"]
    r = [f"x=seq_len({count})/8192"]
    for i,(name,y,p,j,m,u,v,w) in enumerate(terms):
        yu += [f"my calc_{i} (ds:list float) = ds.fold 0.0: \\s x -> s+({y})",
               f"for _ in 0..<{repetitions}:","    my begin = clock::now()",
               f"    my answer = calc_{i} inputs", "    my finish = clock::now()",
               "    say: answer","    say: finish.epoch_nanos-begin.epoch_nanos"]
        py += [f"def f{i}(xs):","    s=0.","    for x in xs:",f"        s+=({p})","    return s"]
        for code,expr in [(py,f"f{i}(xs)"),(np,f"({v}).sum()")]:
            code += [f"for _ in range({repetitions}):","    a=now()", f"    value={expr}",
                     "    b=now()","    print(value)","    print(b-a)"]
        js += [f"function f{i}(xs) {{ let s=0; for(let k=0;k<xs.length;k++) {{const x=xs[k]; s+=({j})}} return s }}",
               f"for(let trial=0;trial<{repetitions};trial++){{const a=now(); const value=f{i}(xs);const b=now();",
               "console.log(value);console.log(Number(b-a))}"]
        ml += [f"let () = for _=1 to {repetitions} do let a=Unix.gettimeofday() in let s=ref 0. in",
               f"  for i=0 to Array.length xs-1 do let x=xs.(i) in s:= !s +. ({m}) done;",
               '  let b=Unix.gettimeofday() in Printf.printf "%.17g\\n%.0f\\n" !s (1e9*.(b-.a)) done']
        rust += [f"for _ in 0..{repetitions} {{let a=Instant::now();let mut s=0.;",
                 f"for &x in black_box(&xs){{s+={u};}}", 'let ns=a.elapsed().as_nanos();println!("{s}\\n{ns}");}']
        # The process timer in R has millisecond resolution.
        r += [f"for (trial in seq_len({repetitions})) {{a=proc.time()[[3]]",
              f"for (k in seq_len(32)) ans=sum({w})",
              'b=proc.time()[[3]]', 'cat(sprintf("%.17g\\n%.0f\\n",ans,(b-a)*1e9/32))}']
    rust += ["}"]
    (root/"Cargo.toml").write_text('[package]\nname="reference"\nversion="0.0.1"\nedition="2024"\n'
                                  '[[bin]]\nname="reference"\npath="reference.rs"\n'
                                  '[dependencies]\nlibm={ version="=0.2.16", default-features=false, features=["force-soft-floats"] }\n')
    for code,ext in [(yu,"yu"),(py,"py"),(np,"array.py"),(js,"cjs"),(ml,"ml"),(rust,"rs"),(r,"R")]:
        (root/("reference."+ext)).write_text("\n".join(code)+"\n")

def run(root, rounds, python, flags):
    assert len(os.sched_getaffinity(0))==1
    env = dict(os.environ,YUAMI_CACHE="off",YULANG_CACHE="off",OPENBLAS_NUM_THREADS="1",
               MKL_NUM_THREADS="1",OMP_NUM_THREADS="1",PYTHONDONTWRITEBYTECODE="1")
    commands=dict(Rust=["./target/release/reference"],Node=["node","reference.cjs"],
                  Python=[python,"reference.py"],NumPy=[python,"reference.array.py"],
                  OCaml=["./reference-ml"],R=["Rscript","--vanilla","reference.R"])
    for entry in flags:
        name, path = entry.split("=",1)
        commands[name]=[str(Path(path).absolute()),"reference.yu"]
    rng=random.Random(215)
    table=csv.writer(sys.stdout,lineterminator="\n")
    table.writerow(("engine","process","case","sample","ns","value"))
    reference={}
    for step in range(rounds):
        order=list(commands)
        rng.shuffle(order)
        if step==0:order.remove("Rust");order.insert(0,"Rust")
        for lang in order:
            lines=subprocess.check_output(commands[lang],cwd=root,env=env,text=True,timeout=120).splitlines()
            assert len(lines)==len(terms)*repetitions*2,(lang,len(lines))
            it=iter(lines)
            for name,*_ in terms:
                for trial in range(repetitions):
                    v=float(next(it))
                    ns=int(next(it))
                    expected=reference.setdefault(name,v)
                    assert ns>0 and math.isclose(v,expected,rel_tol=5e-13,abs_tol=5e-12),(name,lang,v,expected,ns)
                    if lang in ("Rust", "base", "plain", "jit"):
                        assert v.hex()==expected.hex(), (name,lang,v,expected)
                    table.writerow((lang,step,name,trial,ns,v))
            sys.stdout.flush()

def report(path):
    data={}
    reference={}
    with path.open() as f:
        for row in csv.DictReader(f):
            value=float(row["value"])
            expected=reference.setdefault(row["case"],value)
            if row["engine"] in ("Rust", "base", "plain", "jit"):
                assert expected.hex()==value.hex(), row
            if int(row["sample"])>=warm:
                key=row["case"],row["engine"]
                data.setdefault(key,{}).setdefault(int(row["process"]),[]).append(int(row["ns"]))
    print("case engine rounds median_ms min_ms max_ms")
    for (name,lang),runs in sorted(data.items()):
        times=[median(samples)/1e6 for samples in runs.values()]
        print(name,lang,len(times),*(round(t,6) for t in (median(times),min(times),max(times))))

if __name__=="__main__":
    if sys.argv[1]=="generate":
        generate(Path(sys.argv[2]))
    elif sys.argv[1]=="report":
        report(Path(sys.argv[2]))
    else:
        run(Path(sys.argv[1]),int(sys.argv[2]),sys.argv[3],sys.argv[4:])
