"""One load per process, with a separate private cache per source."""
import csv
import os
from pathlib import Path
import statistics
import subprocess
import sys
from time import monotonic_ns

def run(root,cli,articles):
    assert len(os.sched_getaffinity(0))==1
    root.mkdir()
    out=csv.writer(sys.stdout, lineterminator="\n")
    keys="read manifest replay instructions bodies linked validate check prepare sources".split()
    out.writerow(["case","trial","total",*keys])
    for case in ("short","paper","long","math"):
        cache=root/case
        cache.mkdir(mode=0o700)
        env=dict(os.environ,XDG_CACHE_HOME=str(cache),SOURCE_DATE_EPOCH="1800000000")
        for k in ("YUAMI_CACHE","YULANG_CACHE"):
            env.pop(k,None)
        folder=articles/case
        expected=(folder/"Yuami-default.pdf").read_bytes()
        dest=root/(case+".pdf")
        for trial in range(17):
            dest.unlink(missing_ok=True)
            start=monotonic_ns()
            result=subprocess.run([cli,"article.yu","-o",dest],cwd=folder,env=env,
                                  check=True,capture_output=True,timeout=90)
            elapsed=monotonic_ns()-start
            assert dest.read_bytes()==expected
            if trial:
                times={s:int(n) for _,s,n in (row.split("\t") for row in result.stderr.decode().splitlines() if row.startswith("stage\t"))}
                assert times["validate"]>=times["bodies"]+times["linked"]
                out.writerow([case,trial,elapsed,*[times[key] for key in keys]])
                sys.stdout.flush()

def show(file):
    with file.open() as f:
        data=list(csv.DictReader(f))
    print("ms",*list(data[0])[2:])
    for name in ("short","paper","long","math"):
        rows=[row for row in data if row["case"]==name and int(row["trial"])>1]
        assert len(rows)==15
        print(name,*[round(statistics.median(int(r[s]) for r in rows)/1e6,3) for s in list(rows[0])[2:]])

if __name__=="__main__":
    paths=[Path(x).resolve() for x in sys.argv[1:]]
    (show if len(paths)==1 else run)(*paths)
