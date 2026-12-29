"""One build per variant, timed runs include construction of all columns."""
from collections import defaultdict
import csv
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import sys

def compare(work, before, after, python, rounds):
    assert rounds % 2 == 0 and len(os.sched_getaffinity(0)) == 1
    d = Path(__file__).resolve().parent
    work.mkdir()
    ml = work/"fields.ml"
    ml.write_bytes((d/"fields.ml").read_bytes())
    cc, ocaml = work/"c",work/"ocaml"
    subprocess.run(["gcc","-O3",d/"fields.c","-o",cc],check=True)
    subprocess.run(["ocamlopt","-O3","-I","+unix","unix.cmxa",ml,"-o",ocaml],check=True)
    args = {"C":[cc],"OCaml":[ocaml],"Node":[os.environ.get("NODE","node"),d/"fields.js"],
            "R":["Rscript","--vanilla",d/"fields.R"],"NumPy":[python,"-B",d/"fields.py"]}
    for side, version in (("A",before),("B",after)):
        for target in ("script","normal"):
            key = f"{target}-{side}"
            exe = work/key
            subprocess.run(["bash",d/"build.sh",version,exe],check=True,
                           env=dict(os.environ,PROBE="run" if target=="script" else "normal"))
            args[key] = [exe,"15",d/"agg.yu"]
    env = dict(os.environ,XDG_CACHE_HOME=str(work/"cache"),YUAMI_CACHE="off",YULANG_CACHE="off",
               OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1",MKL_NUM_THREADS="1")
    rng = random.Random(177)
    out = csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(["process","engine","trial","ns","words","prepare_ns"])
    for k in range(rounds):
        jobs = ["C","Node","OCaml","R","NumPy","script","normal"]
        rng.shuffle(jobs)
        for job in jobs:
            for key in ([job] if job in args else [job+"-"+s for s in ("BA" if k%2 else "AB")]):
                p = subprocess.run(args[key],cwd=work,env=env,capture_output=True,text=True,timeout=60)
                assert p.returncode==0,(key,p.stderr[:260])
                lines = p.stdout.splitlines()
                assert len(lines)==16,(key,lines[:3])
                prep = int(p.stderr.split()[1]) if key.startswith("normal") else ""
                for i,line in enumerate(lines):
                    words = ""
                    if key.startswith("script"):
                        _, trial, ns, words, result, text = line.split("\t")
                        assert result=='Ok(["()", "()"])' and text=='"37773312\\n"',line
                    else:
                        trial, ns, value = line.split("\t")
                        assert value=="37773312",line
                    assert int(trial)==i and int(ns)>0,line
                    out.writerow([k,key,i,ns,words,prep])
                sys.stdout.flush()

def report(path):
    groups = defaultdict(lambda:defaultdict(list))
    words = {}
    for r in csv.DictReader(path.open()):
        if int(r["trial"])<=5:
            continue
        key = r["engine"]
        groups[key][r["process"]].append(int(r["ns"])/1e6)
        words[key] = r["words"] or "-"
    print("engine processes median_ms min_process_ms max_process_ms script_words")
    for key,rows in sorted(groups.items()):
        values = list(map(median,rows.values()))
        print(key,len(values),*(round(f(values),5) for f in (median,min,max)),words[key])

if __name__=="__main__":
    if len(sys.argv)==2:
        report(Path(sys.argv[1]))
    else:
        compare(*(Path(p).absolute() for p in sys.argv[1:5]),int(sys.argv[5]))
