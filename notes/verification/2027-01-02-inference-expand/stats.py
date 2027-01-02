"""Rebuild summaries from call groups, time samples and allocation counts."""

import csv
import sys
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median

from compare import MODES, noisy, order

p = Path(sys.argv[1])


def read(file):
    with (p / file).open() as f:
        return list(csv.DictReader(f))


def write(file, rows):
    with (p / file).open("w") as f:
        out = csv.DictWriter(f, list(rows[0]), lineterminator="\n")
        out.writeheader()
        out.writerows(rows)


def stats(values, unit):
    return {
        f"{unit}_{k}": round(f(values), 4)
        for k, f in (("median", median), ("min", min), ("max", max))
    }


def summarize():
    rows = read("time.csv")
    n = 6 if noisy(rows) else 4
    assert len(rows) == 43 * len(MODES) * n
    samples = {}
    for i, r in enumerate(rows):
        j, turn = divmod(i, len(MODES))
        run, file = divmod(j, 43)
        m = order(run, file)[turn]
        assert (int(r["run"]), int(r["file"]), int(r["turn"]), r["mode"]) == (
            run,
            file,
            turn,
            m,
        )
        for clock in ("elapsed", "thread"):
            samples[clock, run, file, m] = int(r[clock + "_ns"])
    allocations = {m: read(m + ".csv") for m in ("off", "on")}
    assert all(len(group) == 86 for group in allocations.values())
    names = [r["case"] for r in allocations["off"]][:43]
    for group in allocations.values():
        assert [r["case"] for r in group] == names * 2

    def costs(mode, clock, indices, runs):
        return [sum(samples[clock, j, i, mode] for i in indices) / 1e6 for j in runs]

    def count(mode, phase, metric, indices):
        return sum(
            int(allocations[mode][i + 43 * (phase == "warm")][metric]) for i in indices
        )

    changes = []
    for title, indices in [
        ("all", range(43)),
        ("first5", range(5)),
        ("rest", range(5, 43)),
        *((name, [i]) for i, name in enumerate(names)),
    ]:
        for phase, runs in [("cold", [0]), ("warm", range(1, n))]:
            for a, b in [("base", "off"), ("off", "on"), ("base", "on")]:
                row = {
                    "group": title,
                    "phase": phase,
                    "before": a,
                    "after": b,
                    "pairs": len(runs),
                }
                for clock in ("elapsed", "thread"):
                    prev, cur = (
                        costs(a, clock, indices, runs),
                        costs(b, clock, indices, runs),
                    )
                    row.update(stats(prev, clock + "_before_ms"))
                    row.update(stats(cur, clock + "_after_ms"))
                    row.update(
                        stats(
                            [100 * (y / x - 1) for x, y in zip(prev, cur)],
                            clock + "_pct",
                        )
                    )
                for metric in ("events", "units"):
                    for m in ("off", "on"):
                        row[metric + "_" + m] = (
                            count(m, phase, metric, indices) if a == "off" else ""
                        )
                changes.append(row)
    write("summary.csv", changes)


def profile():
    records = read("profile.csv")
    stages = ["erased", "lookup", "setup", "run", "result", "save"]
    metrics = ["n", "repeat", "same", "leaf", "cells", "steps", "sends", "ties"]
    totals = defaultdict(Counter)
    for r in records:
        times = {k: int(r[k]) for k in ["dag", *stages, "same_ns"]}
        times["expand"] = sum(times[k] for k in stages)
        assert 0 <= int(r["same"]) <= int(r["repeat"]) <= int(r["n"])
        assert 0 <= times["same_ns"] <= times["expand"]
        assert (r["route"] == "dag") == (r["cls"] == "hit")
        assert (r["route"] == "dag") == (not times["expand"])
        for key in ("all", "file", "cls", "route", "why"):
            g = totals[r["phase"], key, r.get(key, "all")]
            g.update({k: int(r[k]) for k in metrics})
            g.update(times)
    result = []
    for (phase, axis, value), g in sorted(totals.items()):
        total = totals[phase, "all", "all"]
        result.append(
            dict(
                phase=phase,
                axis=axis,
                value=value,
                **{k: g[k] for k in metrics},
                **{
                    k.removesuffix("_ns") + "_ms": round(g[k] / 1e6, 5)
                    for k in ["dag", *stages, "expand", "same_ns"]
                },
                expand_pct=round(100 * g["expand"] / total["expand"], 4),
            )
        )
    write("stages.csv", result)


def parts():
    profile_groups = read("profile.csv")
    calls = Counter()
    for r in profile_groups:
        calls[r["phase"], r["file"]] += int(r["n"])
    rows = read("flow.csv")
    assert len(rows) == 86
    totals = defaultdict(Counter)
    for i, row in enumerate(rows):
        phase, file = row["phase"], row["file"]
        assert divmod(i, 43) == (int(phase) - 1, int(file))
        counts = {k: int(v) for k, v in row.items() if k not in ("phase", "file")}
        assert counts["library"] + counts["other"] == calls[phase, file]
        for kind in ("inner", "outer"):
            assert counts[kind] == sum(
                counts[kind + "_" + k]
                for k in ("eligible", "pending", "nonunit", "tails", "guard")
            )
        for group in ("all", file):
            totals[phase, group].update(counts)
    records = []
    for (phase, file), g in sorted(totals.items()):
        combined = sum(
            g[key + "_ns"] for key in ("library", "other", "callback", "inner", "outer")
        )
        assert combined <= g["elapsed_ns"]
        if not combined:
            continue
        for key in ("library", "other", "callback", "inner", "outer"):
            ns = g[key + "_ns"]
            row = {
                "phase": phase,
                "file": file,
                "section": key,
                "n": g[key],
                "ms": round(ns / 1e6, 5),
                "pct_finish": round(100 * ns / combined, 4),
            }
            for reason in ("eligible", "pending", "nonunit", "tails", "guard"):
                row[reason] = g[key + "_" + reason] if key in ("inner", "outer") else ""
            records.append(row)
    write("parts.csv", records)


def coverage():
    groups = defaultdict(Counter)
    for row in read("trees.csv"):
        groups[row["phase"], row["mode"]].update(
            {k: int(row[k]) for k in ("roots", "calls", "bodies", "steps", "expand_ns")}
        )
    results = []
    for phase in ("1", "2"):
        targets = [
            r
            for r in read("profile.csv")
            if r["phase"] == phase and r["route"] in ("body", "prepare")
        ]
        total = sum(int(r["n"]) for r in targets)
        counts = Counter()
        for mode in ("unique", "mixed", "stable"):
            counts.update(groups[phase, mode])
        assert counts["calls"] == total == counts["bodies"]
        assert counts["expand_ns"] == sum(
            int(r[k])
            for r in targets
            for k in ("setup", "lookup", "run", "result", "save", "erased")
        )
        for mode in (
            "shape",
            "site",
            "depth",
            "trace",
            "quiet",
            "unique",
            "mixed",
            "stable",
        ):
            g = groups[phase, mode]
            assert g["roots"] <= g["bodies"] <= total
            assert g["bodies"] <= g["calls"]
            results.append(
                {
                    "phase": phase,
                    "mode": mode,
                    "roots_or_keys": g["roots"],
                    "calls": g["calls"],
                    "bodies": g["bodies"],
                    "body_pct": round(100 * g["bodies"] / total, 4),
                    "expand_ms": round(g["expand_ns"] / 1e6, 5),
                }
            )
    write("coverage.csv", results)


if __name__ == "__main__":
    profile()
    parts()
    coverage()
    summarize()
