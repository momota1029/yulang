"""Interleave the local-row test with independent implementations on one CPU."""
import csv, os, subprocess, sys
from pathlib import Path
from statistics import median

def compare(src, directory, base, storage):
    assert len(os.sched_getaffinity(0)) == 1
    env = dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off", OPENBLAS_NUM_THREADS="1")
    py = """import sys, runpy, time
run = runpy.run_path(sys.argv[1])["solve"]
print("ready")
for line in sys.stdin:
    start = time.perf_counter_ns()
    answer = run(line.strip())
    print(time.perf_counter_ns()-start, 0, answer, sep="\\t")
"""
    binaries = {"base":[base], "storage":[storage],
                "Node":["node", src/"algorithms/reference.cjs"],
                "Python":[sys.executable,"-B","-c",py,src/"algorithms/cases.py"],
                "Rust":[directory/"algorithms-rust"], "C":[directory/"algorithms-c"]}
    out = csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(["engine","process","trial","ns","answer"])
    for i in range(8):
        order = list(binaries)
        offset = (i//2) % len(order)
        order = order[offset:] + order[:offset]
        for tag in (order if i%2 == 0 else reversed(order)):
            local = tag in ("base","storage")
            request = "inside\n"+"run\n"*6+"end\n" if local else "edit\n"*6
            lines = subprocess.check_output(binaries[tag],cwd=directory, env=env, input=request,
                                            timeout=60,text=True).splitlines()
            assert lines[0]=="ready"
            if local:
                assert lines[1].startswith("case\tregisters\t") and lines[-1]=="done"
                data = lines[2:-1]
            else:
                data = lines[1:]
            assert len(data)==6
            for trial, line in enumerate(data):
                ns, _, answer = line.split("\t")
                assert answer == "(326, 107841, 16902693)" and int(ns)>0
                out.writerow([tag, i, trial, ns, answer])
            sys.stdout.flush()

if len(sys.argv)==2:
    rows = list(csv.DictReader(Path(sys.argv[1]).open()))
    print("engine median_ms min_ms max_ms")
    for name in sorted(set(row["engine"] for row in rows)):
        ts = [median(int(r["ns"])/1e6 for r in rows if r["engine"]==name
                     and int(r["process"])==i and int(r["trial"])>=2) for i in range(8)]
        print(name,*(round(t,5) for t in (median(ts),min(ts),max(ts))))
else:
    compare(*(Path(s).resolve() for s in sys.argv[1:]))
