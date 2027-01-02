"""Replay three serial profiles with identical job boundaries."""
from collections import Counter, defaultdict
import csv
from itertools import groupby
from pathlib import Path
from statistics import median
import sys

from extract import save
from model import dag, estimate, prefix, ahead, rolling

strategies = {
    "strict": (32, False, False),
    "filtered": (32, False, False),
    "bytes": (32, False, True),
    "pair": (2, False, False),
    "eight": (8, False, False),
    "oracle": (32, True, True),
    "prefix": (32,2),
    "prefix8": (32,8),
    "ahead": (32,False),
    "adaptive": (32,True),
    "rolling": (32,0,False),
    "long": (32,128,False),
    "transport": (32,0,True),
    "feedback": (32,0,False,True),
    "select": (32,128,False,True),
    "admit": (32,128,False,True,True),
    "trial": (32,0,False,True,True),
}


def table(path):
    with path.open() as f:
        for row in csv.DictReader(f):
            yield {k: (set(map(int, v.split())) if k in ("deps", "positive", "negative")
                       else int(v)) for k,v in row.items()}


def strict(jobs):
    return [dict(j, pre=j["strict"], good=j["checked"]) for j in jobs]


def profile(waves, sample):
    stats = Counter()
    for jobs in waves:
        serial = sum(j[sample] for j in jobs)
        stats["work"] += serial
        stats["good_ns"] += sum(j[sample] for j in jobs if j["good"])
        stats["checked_ns"] += sum(j[sample] for j in jobs if j["checked"])
        stats["opaque_ns"] += sum(j[sample] for j in jobs if j["opaque"])
        stats["no_export_ns"] += sum(j[sample] for j in jobs if not j["result"])
        for observed, label in [(False,"order"), (True,"observed")]:
            width = gain = bound = start = 0
            for _, span in groupby(jobs, key=lambda j: j["part"]):
                segment = list(span)
                stop = start + len(segment)
                local = [dict(j, **{k: {i-start for i in j[k] if start <= i < stop}
                                    for k in ("deps", "positive", "negative")})
                         for j in segment]
                initial, saved, ceiling = dag(local, sample, observed)
                width += initial
                gain += saved
                bound += ceiling
                start = stop
            stats[label+"_gain"] += gain
            stats[label+"_bound"] += bound
            stats[label+"_width"] += width
        for name, args in strategies.items():
            if name in ("rolling","long","transport","feedback","select","admit","trial"):
                counts = rolling(jobs, sample, *args)
            elif name in ("ahead","adaptive"):
                counts = ahead(jobs, sample, *args)
            elif name.startswith("prefix"):
                counts = prefix(jobs, sample, *args)
            else:
                counts = estimate(strict(jobs) if name == "strict" else jobs, sample, *args)
            for field in ("blocks", "sent", "ge8", "full", "failed", "conflicts", "rejected",
                          "gain", "waste", "sent_ns"):
                stats[f"{name}_{field}"] += counts[field]
    return stats


def summarize(part, p, case, waves):
    counts = Counter()
    for row in case:
        counts.update(row)
    for k in list(counts):
        if k in ["pass_id", "file"] or k.startswith(("cpu_", "base","trace")):
            del counts[k]
    counts["max_ready"] = max(r["max_ready"] for r in case)
    detail = []
    for i in range(1,4):
        jobs = profile(waves, f"t{i}")
        base = sum(c[f"base{i}"] for c in case)
        trace = sum(c[f"trace{i}"] for c in case)
        assert jobs["work"] <= trace
        row = dict(part=part, pass_id=p, sample=i, base=base, trace=trace,
                   change=round(100*(trace/base - 1),4), **jobs)
        detail.append(row)
    summary = []
    for key in ("work", "checked_ns", "good_ns", "opaque_ns", "no_export_ns", "order_gain",
                "observed_gain", "observed_bound", *(s+"_gain" for s in strategies)):
        for fee in ([0,5,20,50] if key[:-5] in strategies else [0]):
            batches = [r.get(key[:-5]+"_blocks", 0) for r in detail]
            values = [r[key] - n*fee*1000 for r,n in zip(detail,batches)]
            pct = [100*v/r["trace"] for v,r in zip(values,detail)]
            summary.append(dict(
                part=part, pass_id=p, metric=key, fee_us=fee,
                ns=median(values), low_ns=min(values), high_ns=max(values),
                pct=round(median(pct),4), low_pct=round(min(pct),4), high_pct=round(max(pct),4)))
    return dict(part=part, pass_id=p, **counts), detail, summary


def main(folder):
    groups = defaultdict(list)
    for key, series in groupby(table(folder/"jobs.csv"),
                               key=lambda j: (j["pass_id"], j["file"], j["wave"])):
        groups[key[:2]].append(list(series))
    totals, timings, summary = [], [], []
    cases = list(table(folder/"cases.csv"))
    assert [(r["pass_id"],r["file"]) for r in cases] == [(p,i) for p in (1,2) for i in range(43)]
    for p in (1,2):
        for label, ids in (("all",range(43)), ("large",range(3)), ("rest", range(3,43))):
            subset = [c for c in cases if c["pass_id"] == p and c["file"] in ids]
            waves = [w for i in ids for w in groups[p,i]]
            assert sum(c["collect"] for c in subset) == sum(map(len,waves))
            stats, detail, results = summarize(label, p, subset, waves)
            totals.append(stats)
            timings.extend(detail)
            summary.extend(results)
    save(folder/"counts.csv", totals)
    save(folder/"samples.csv", timings)
    save(folder/"summary.csv", summary)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
