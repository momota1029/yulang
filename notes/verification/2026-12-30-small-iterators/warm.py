"""Use more warm-ups to distinguish sustained throughput from the first few calls."""
import csv
import os
import subprocess
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median

warm, measured = 48, 24
count = warm + measured


def programs(src, dst):
    dst.mkdir()
    js = (src/"e.js").read_text()
    py = (src/"e.py").read_text()
    yu = (src/"bfs.yu").read_text()
    assert js.count("for(let i=0;i<6;i++){const s=process.hrtime") == 1
    assert py.count("for _ in range(6): s=time.perf_counter") == 1
    assert yu.count("my a0_ =") == 1
    (dst/"bfs.js").write_text(js.replace("i<6;i++){const s=process.hrtime",
                                         f"i<{count};i++){{const s=process.hrtime"))
    (dst/"bfs.py").write_text(py.replace("range(6): s=time.perf_counter",
                                         f"range({count}): s=time.perf_counter"))
    (dst/"bfs.yu").write_text(yu.split("my a0_ =")[0] + f"""for _ in 0..<{count}:
    my a = clock::now()
    my ans = f()
    my b = clock::now()
    say: ans
    say: b.epoch_nanos - a.epoch_nanos
""")


def run(d, engines):
    assert len(os.sched_getaffinity(0)) == 1
    cmds = {k:[str(v), "run", "--depth", "65536", "bfs.yu"] for k,v in engines.items()}
    cmds["Python"] = ["python3", "-B", "bfs.py", "bfs"]
    cmds["Node"] = ["node", "--stack-size=30000", "bfs.js", "bfs"]
    cmds["Rust"] = [str(d/"maze"), str(count)]
    rows = csv.writer(sys.stdout, lineterminator="\n")
    rows.writerow("process engine trial ns result".split())
    for i in range(12):
        for k in (list(cmds) if i%2 == 0 else reversed(cmds)):
            lines = subprocess.check_output(cmds[k], cwd=d, text=True, timeout=90,
                env=dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off")).splitlines()
            assert len(lines) == 2*count
            for j, (out, ns) in enumerate(zip(lines[::2], lines[1::2])):
                assert out == "24360" and int(ns) > 0, (k, out, ns)
                rows.writerow([i, k, j, ns, out])
            sys.stdout.flush()


def report(path):
    groups = defaultdict(lambda:defaultdict(list))
    for row in csv.DictReader(path.open()):
        if int(row["trial"]) >= warm:
            groups[row["engine"]][row["process"]].append(int(row["ns"])/1e6)
    print("engine processes median_ms min_ms max_ms")
    for k, by_process in sorted(groups.items()):
        assert len(by_process) == 12 and all(len(v) == measured for v in by_process.values())
        xs = list(map(median, by_process.values()))
        print(k, len(xs), *(round(x,6) for x in (median(xs), min(xs), max(xs))))


if __name__ == "__main__":
    d = Path(sys.argv[1]).resolve()
    if len(sys.argv) == 2:
        report(d)
    elif sys.argv[2] == "inputs":
        programs(Path(sys.argv[3]), d)
    else:
        run(d, {k:Path(v).resolve() for k,v in (a.split("=",1) for a in sys.argv[2:])})
