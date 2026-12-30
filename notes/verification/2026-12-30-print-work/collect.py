"""Rank self time by source position. Never attribute ambiguous matches."""
import csv
import os
from pathlib import Path
from statistics import median
import subprocess
import sys

def collect(root, src, paper, before, instrumented, rounds):
    assert len(os.sched_getaffinity(0)) == 1
    root.mkdir()
    env = dict(os.environ, SOURCE_DATE_EPOCH="1800000000",
               XDG_CACHE_HOME=str(root / "cache"), YUAMI_CACHE="off", YULANG_CACHE="off")
    (root / "cache").mkdir(mode=0o700)
    totals = csv.writer(sys.stdout, lineterminator="\n")
    totals.writerow(["case", "phase", "calls", "entries", "self_us", "steps",
                     "rolled_back", "ambiguous_calls", "unknown_calls"])
    locations = csv.writer((root / "locations.csv").open("w"), lineterminator="\n")
    locations.writerow(["case","phase","file","line","from","to","members",
                        "calls","self_us","inclusive_us","steps","rolled_back"])
    catches = csv.writer((root / "catches.csv").open("w"), lineterminator="\n")
    catches.writerow(["case","file","line","from","to","unit","late","empty","needed","count"])
    lib = [(str(path.relative_to(src)),path.read_bytes())
           for path in sorted((src / "lib").rglob("*.yu"))]
    for case in ("short","paper","math","long","anova","bayes"):
        d = root / case
        d.mkdir()
        pdf = case not in ("anova","bayes")
        path = paper/case/"article.yu" if pdf else src/"examples/stats"/(case+".yu")
        inp = d / path.name
        inp.write_bytes(path.read_bytes())
        modules = lib + [(path.name,inp.read_bytes())]
        def run(binary,trial):
            args = [binary, inp.name] if pdf else [binary, "--print-roots", inp.name]
            dest = d / f"{trial}.pdf"
            if pdf:
                args += ["-o",dest]
            cmd = subprocess.run(args, cwd=d, env=env, capture_output=True)
            stderr = cmd.stderr.decode().splitlines()
            other = [ln for ln in stderr if not ln.startswith(("body_work ", "catch_work "))]
            assert cmd.returncode == 0, (case, other[:6])
            if trial==0:
                from collections import Counter
                counts = Counter(tuple(map(int,ln.split()[1:])) for ln in stderr if ln.startswith("catch_work "))
                for (a,b,flags), count in sorted(counts.items()):
                    entries = [(p,raw.count(b"\n",0,a)+1) for p,raw in modules
                               if len(raw)>=b and raw[a:a+6]==b"catch "]
                    file,line = entries[0] if len(entries)==1 else ("unknown",0)
                    catches.writerow([case,file,line,a,b,*(int(bool(flags&k)) for k in (1,2,4,8)),count])
            result = (cmd.stdout,other,dest.read_bytes() if pdf else None)
            return result, [ln.split() for ln in stderr if ln.startswith("body_work ")]
        expected, _ = run(before,-1)
        groups = {}
        for trial in range(rounds+1):
            value, rows = run(instrumented, trial)
            assert value == expected and rows, case
            this = {}
            for _, n, a, b, ns, own, steps, sub, sample in rows:
                key = (int(n),int(a),int(b),bytes.fromhex(sample))
                c = this.setdefault(key, [0,0,0,0,0])
                c[0] += 1
                c[1] += int(own)
                c[2] += int(ns)
                c[3] += int(steps) - int(sub)
                c[4] += int(sub)>int(steps)
            if trial==0:
                groups = {k:[] for k in this}
            else:
                assert this.keys()==groups.keys(), case
                for key, values in this.items():
                    groups[key].append(values)
        for phase in ("expand","infer"):
            rows = []
            for (n,a,b,sample), trials in groups.items():
                if (phase=="expand") != (n==0):
                    continue
                matches = [(p,s.count(b"\n",0,a)+1) for p,s in modules
                           if len(s)>=b and s[a:a+len(sample)]==sample]
                file,line = matches[0] if len(matches)==1 else (
                    "ambiguous" if matches else "unknown", 0)
                assert len({(v[0],v[3],v[4]) for v in trials})==1
                count, own, ns, steps, rollback = map(median, zip(*trials))
                rows.append([file,line,a,b,n,count,round(own/1000,1),round(ns/1000,1),steps,rollback])
            rows.sort(key=lambda x: (-x[6],x[0],x[1]))
            for r in rows:
                locations.writerow([case,phase,*r])
            totals.writerow([case,phase,sum(r[5] for r in rows),len(rows),
                             round(sum(r[6] for r in rows),1),sum(r[8] for r in rows),
                             sum(r[9] for r in rows),sum(r[5] for r in rows if r[0]=="ambiguous"),
                             sum(r[5] for r in rows if r[0]=="unknown")])

if __name__ == "__main__":
    collect(*(Path(arg).resolve() for arg in sys.argv[1:6]),int(sys.argv[6]))
