"""An equal number of each order on identical and edited warm manuscripts."""
from collections import defaultdict
from itertools import permutations
from pathlib import Path
from runpy import run_path
from statistics import median
import csv
import os
import random
import sys

document = run_path(str(Path(__file__).resolve().parents[1]/"2026-12-30-article-edits"/"edit.py"))
cases = ["same","text","title","remove"]
def compare(root, binary, rounds):
    assert len(os.sched_getaffinity(0)) == 1
    root.mkdir(mode=0o700)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow("engine,case,trial,wall_ns,cpu_ns,pages,digest".split(","))
    jobs, expected = {}, {}
    settings = dict(os.environ, SOURCE_DATE_EPOCH="1800000000", OMP_NUM_THREADS="1",
                    OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
    for k in ("YUAMI_CACHE", "YULANG_CACHE"):
        settings.pop(k,None)
    for name, exe in binary.items():
        work = root/name
        work.mkdir(mode=0o700)
        env = dict(settings,XDG_CACHE_HOME=str(work))
        src = work/"article.yu"
        src.write_text(document["article"]("same",0))
        command = [str(exe),"article.yu","-o","article.pdf"]
        document["execute"](work,command,env)
        image, = work.rglob("*.yuc")
        jobs[name] = (work,src,command,env,image,image.read_bytes())
        if not expected:
            for case in cases:
                src.write_text(document["article"](case,0))
                _,_,pdf = document["execute"](work,command,dict(env,YUAMI_CACHE="off",YULANG_CACHE="off"))
                expected[case] = document["verify"](pdf,case)
    rng = random.Random(209)
    orders = list(permutations(jobs))*rounds
    rng.shuffle(orders)
    for trial,order in enumerate([tuple(jobs)]+orders):
        rng.shuffle(cases)
        for case in cases:
            for name in order:
                work,src,command,env,image,seed = jobs[name]
                src.write_text(document["article"](case,0))
                wall,cpu,pdf = document["execute"](work,command,env)
                assert image.read_bytes()==seed
                pages,digest = document["verify"](pdf,case)
                assert (pages,digest)==expected[case]
                writer.writerow([name,case,trial,wall,cpu,pages,digest])
                sys.stdout.flush()

def report(path):
    results=defaultdict(lambda: defaultdict(dict))
    for r in csv.DictReader(path.open()):
        if int(r["trial"]):
            results[r["case"]][r["engine"]][r["trial"]] = int(r["wall_ns"])/1e6
    print("case engine rounds median_ms min_ms max_ms faster_than_base median_over_base faster_than_rows median_over_rows")
    for case,groups in sorted(results.items()):
        for name,values in groups.items():
            xs=list(values.values())
            row=[case,name,len(xs),round(median(xs),3),round(min(xs),3),round(max(xs),3)]
            for ref in ("base","rows"):
                ratio = [v/groups[ref][i] for i,v in values.items()]
                row.extend([sum(v<1 for v in ratio),round(median(ratio),4)])
            print(*row)

if __name__ == "__main__":
    if len(sys.argv)==2:
        report(Path(sys.argv[1]))
    else:
        compare(Path(sys.argv[1]).resolve(),dict(zip(("base","rows","link"),
                (Path(s).resolve() for s in sys.argv[2:5]),strict=True)),int(sys.argv[5]))
