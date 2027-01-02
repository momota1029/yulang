"""How much could a more capable transfer change the earlier admit estimate?"""
from collections import Counter
import csv
from itertools import groupby
from pathlib import Path
from statistics import median
import sys

prior = Path(__file__).resolve().parent.parent / "2027-01-02-inference-ready"
sys.path.insert(0, str(prior))
from simulate import rolling, save, table

# Cumulative, post-hoc assumptions. A count alone cannot validate a transfer.
levels = {
    "closed": lambda x: False,
    "no_writes": lambda x: not (x["numeric"] or x["plans"] or x["arguments"] or x["other"]),
    "no_other": lambda x: not x["other"],
    "with_columns": lambda x: x["other"] == x["column_plans"],
    "all": lambda x: True,
}


def project(jobs, was, sample, accept):
    stats = Counter()
    for _, wave in groupby(enumerate(jobs), key=lambda p: (p[1]["file"], p[1]["wave"])):
        current = []
        for idx, job in wave:
            if idx in was and accept(was[idx]):
                stats["extra"] += 1
                stats["extra_ns"] += job[sample]
                job = dict(job, good=1)
            current.append(job)
        stats.update(rolling(current, sample, 32, 128, False, True, True))
    return stats


def main(folder):
    with (folder/"causes.csv").open() as f:
        causes = {int(x["index"]): {k: int(v) for k,v in x.items() if k != "reason"}
                  for x in csv.DictReader(f)}
    with (folder/"positions.csv").open() as f:
        for loc in csv.DictReader(f):
            details = dict(pair.split('=') for pair in loc["details"].split())
            causes[int(loc["index"])]["column_plans"] = int(details.get("column_plans", 0))
    cases = list(table(prior/"cases.csv"))
    rows = list(table(prior/"jobs.csv"))
    assert set(causes) == {i for i,j in enumerate(rows) if j["opaque"]}
    with (prior/"samples.csv").open() as f:
        previous = {(int(x["pass_id"]), int(x["sample"])): x
                    for x in csv.DictReader(f) if x["part"] == "all"}
    output = []
    for p in (1,2):
        group = [(i,j) for i,j in enumerate(rows) if j["pass_id"] == p]
        new = {k: causes[i] for k,(i,j) in enumerate(group) if i in causes}
        jobs = [j for i,j in group]
        for level, accept in levels.items():
            profiles = []
            for s in (1,2,3):
                t = sum(c[f"trace{s}"] for c in cases if c["pass_id"] == p)
                m = project(jobs, new, f"t{s}", accept)
                if level == "closed":
                    for field in ("gain","sent","failed","waste"):
                        assert m[field] == int(previous[p,s]["admit_"+field])
                for fee in (0,5,20,50):
                    m[f"pct_{fee}"] = 100*(m["gain"] - m["sent"]*fee*1000)/t
                profiles.append(m)
            out = dict(pass_id=p, allow=level)
            for key in ("extra","extra_ns","sent","failed","waste","gain",
                        "pct_0","pct_5","pct_20","pct_50"):
                values = [v[key] for v in profiles]
                for suffix,agg in (("",median),("_min",min),("_max",max)):
                    out[key+suffix] = round(agg(values),4)
            output.append(out)
    save(folder/"opportunity.csv",output)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
