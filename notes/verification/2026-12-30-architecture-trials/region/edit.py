"""Same row recurrence, three ways of initializing it. CPU affinity set by caller."""
from pathlib import Path
from statistics import median
import csv, os, random, re, subprocess, sys

def reference():
    row = list(range(321))
    for i in range(384):
        old = row
        row = [i+1]
        for j in range(320):
            same = (37*i + i//11) % 19 == (23*j + j//17) % 19
            row.append(min(old[j+1]+1, row[-1]+1, old[j]+(not same)))
    return str((row[-1], sum(row), sum(i*v for i,v in enumerate(row, 1))))

def run(src, d, engines):
    d.mkdir()
    expected = reference()
    programs = {"inside": (src/"diagnostics/edit_local.yu").read_text(),
                "outside": (src/"algorithms/edit.yu").read_text()}
    old = r"(0..320).map: \j -> j"
    assert programs["inside"].count(old) == 1
    programs["extra"] = programs["inside"].replace(old, old+" + builtin::int_mod j 1")
    for k, v in programs.items():
        (d/(k+".yu")).write_text(v)
    assert len(os.sched_getaffinity(0)) == 1
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow("case process engine trial ns local_steps range_elements batch_elements result".split())
    rng = random.Random(242)
    for i in range(8):
        names = list(programs)
        rng.shuffle(names)
        for name in names:
            for tag in (list(engines) if i%2 == 0 else reversed(engines)):
                lines = subprocess.check_output([engines[tag]], cwd=d,
                    input=name+"\n"+"run\n"*6+"observe\nend\n", text=True, timeout=60,
                    env=dict(os.environ,YULANG_CACHE="off",YUAMI_CACHE="off")).splitlines()
                assert len(lines)==10 and lines[1].startswith("case\tregisters\t"), lines[:2]
                values = [int(re.search(r"\b"+k+r": (\d+)", lines[8])[1])
                          for k in ("local_steps", "range_elements", "batch_elements")]
                for t,line in enumerate(lines[2:8]):
                    ns, cpu, result = line.split("\t")
                    assert result == expected and int(ns)>0, (tag,name,result,expected)
                    out.writerow([name,i,tag,t,ns,*values,result])
                sys.stdout.flush()

def report(path):
    data = list(csv.DictReader(path.open()))
    print("case engine median_ms min_ms max_ms local_steps range_elements batch_elements")
    for case, tag in sorted(set((r["case"],r["engine"]) for r in data)):
        group = [r for r in data if (r["case"],r["engine"])==(case,tag)]
        stats, = set(tuple(r[k] for k in ("local_steps","range_elements","batch_elements")) for r in group)
        ts = [median(int(r["ns"])/1e6 for r in group if int(r["process"])==i and int(r["trial"])>=2)
              for i in range(8)]
        print(case,tag,*(round(v,5) for v in (median(ts),min(ts),max(ts))),*stats)

if len(sys.argv)==2:
    report(Path(sys.argv[1]))
else:
    run(Path(sys.argv[1]), Path(sys.argv[2]), {k:Path(v).resolve() for k,v in (x.split("=",1) for x in sys.argv[3:])})
