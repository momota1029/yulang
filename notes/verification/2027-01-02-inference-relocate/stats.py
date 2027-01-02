"""Reconstruct phase summaries from grouped observations."""

import csv
import sys
from collections import Counter, defaultdict
from pathlib import Path

from extract import FLAGS

p = Path(sys.argv[1])


def write(name, rows):
    with (p / name).open("w") as f:
        out = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        out.writeheader()
        out.writerows(rows)


def accumulate():
    with (p / "regions.csv").open() as f:
        rows = list(csv.DictReader(f))
    stats = defaultdict(Counter)
    columns = [
        "n",
        "bodies",
        "calls",
        "ns",
        "cells",
        "steps",
        "ties",
        "roots",
        "links",
        "flow",
        "reads",
        "writes",
        "fixed",
        "jumps",
        "atoms",
    ]
    forecasts = ("one", "two", "four", "clean", "clean2")
    for r in rows:
        phase, mode = r["phase"], r["mode"]
        metrics = {k: int(r[k]) for k in columns}
        assert 0 < metrics["n"] <= metrics["bodies"] <= metrics["calls"]
        flags = int(r["risk"])
        assert flags < 1 << len(FLAGS)
        assert mode not in ("bound", "readonly", "strict") or metrics["fixed"] == 0
        assert mode not in ("readonly", "strict") or metrics["writes"] == 0
        assert mode != "strict" or (flags & ~(1 << 7)) == 0
        stats[phase, mode, "total", "all"].update(metrics)
        stats[phase, mode, "file", r["file"]].update(metrics)
        if mode in forecasts:
            assert r["named"] != "cold"
            stats[
                phase, mode, "outcome", "hit" if r["named"] == "match" else "miss"
            ].update(metrics)
            if r["named"] != "match":
                stats[phase, mode, "miss", r["named"]].update(metrics)
            elif r["strict"] == "0":
                stats[phase, mode, "overlap", "hit-with-risk"].update(metrics)
        if mode in ("all", "trace"):
            for axis in ("reason", "named", "shift"):
                stats[phase, mode, axis, r[axis]].update(metrics)
            if r["reason"] == "ok" and r["named"] != "cold":
                pair = (
                    ("hit" if r["shift"] == "match" else "miss")
                    + "-"
                    + ("hit" if r["named"] == "match" else "miss")
                )
                stats[phase, mode, "shift-named", pair].update(metrics)
        if (
            mode in ("trace", "named", "bound", "readonly", "strict")
            and r["named"] == "match"
        ):
            for i, label in enumerate(FLAGS):
                if flags & (1 << i):
                    stats[phase, mode, "flag", label].update(metrics)
    result = []
    for phase in ("1", "2"):
        total = stats[phase, "all", "total", "all"]
        assert total["n"] == total["bodies"]
        for mode in (
            "trace",
            "shift",
            "named",
            "bound",
            "readonly",
            "strict",
            *forecasts,
        ):
            current = stats[phase, mode, "total", "all"]
            assert current["bodies"] <= total["bodies"] and current["ns"] <= total["ns"]
            if mode in forecasts:
                assert (
                    sum(stats[phase, mode, "outcome", k]["n"] for k in ("hit", "miss"))
                    == current["n"]
                )
        for mode in ("all", "trace"):
            for axis in ("reason", "shift", "named"):
                assert (
                    sum(
                        v["n"]
                        for (ph, m, a, _), v in stats.items()
                        if (ph, m, a) == (phase, mode, axis)
                    )
                    == stats[phase, mode, "total", "all"]["n"]
                )
    for (phase, mode, axis, key), g in sorted(stats.items()):
        total = stats[phase, "all", "total", "all"]
        result.append(
            dict(
                phase=phase,
                mode=mode,
                axis=axis,
                key=key,
                n=g["n"],
                bodies=g["bodies"],
                pct=round(100 * g["bodies"] / total["bodies"], 3),
                calls=g["calls"],
                expand_ms=round(g["ns"] / 1e6, 5),
                pct_time=round(100 * g["ns"] / total["ns"], 3),
                **{k: g[k] for k in columns[4:]},
            )
        )
    write("summary.csv", result)


if __name__ == "__main__":
    accumulate()
