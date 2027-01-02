"""Aggregate the non-forced inline version using the same paired harness."""
from pathlib import Path
from statistics import median
import csv
import sys

root=Path(sys.argv[1])


def rows(name):
    with (root / (name+".csv")).open() as f:
        return list(csv.DictReader(f))


assert all(r["before_sha256"] == r["after_sha256"] for r in rows("records"))
for case in ("math","paper"):
    v=["before","after"]
    pdf, = {r["pdf_sha256"] for r in rows("wall") if r["version"] in v and r["case"]==case}
    digest, = {r["digest"] for r in rows("pilot") if r["case"]==case}
    if (root.parent/"wall.csv").exists():
        assert all(r["pdf_sha256"]==pdf for r in rows("../wall") if r["case"]==case and r["version"] in v)
        assert all(r["digest"]==digest for r in rows("../pilot") if r["case"]==case)
    for names, n in [(("wall",),3),(("pilot",),3),(("from-before","from-after"),48)]:
        values=[[],[]]
        for seq in names:
            for xs,version in zip(values,v):
                obs=[r for r in rows(seq) if r["case"]==case and r["version"]==version]
                assert [int(r["trial"]) for r in obs]==list(range(n+1))
                assert all(r.get("digest",digest)==digest for r in obs)
                xs.extend(int(r["wall_ns"])/int(r.get("calls",1))/1e6 for r in obs[1:])
        rates=[100*(1-b/a) for a,b in zip(*values,strict=True)]
        print(case,names[0],*(f"{median(xs):.3f} [{min(xs):.3f}, {max(xs):.3f}]" for xs in values),
              f"{median(rates):.2f}%",sum(r>0 for r in rates),"of",len(rates))
