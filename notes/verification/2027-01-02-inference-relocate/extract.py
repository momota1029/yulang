"""Join the shadow output with the previous experiment's call-tree census."""

import csv
import sys
from collections import Counter, defaultdict
from itertools import groupby
from pathlib import Path

from trees import measure
from visits import joined

FLAGS = [
    "send",
    "pin",
    "exit",
    "first",
    "reference",
    "label",
    "opaque",
    "alias",
    "path",
    "position",
    "cast",
    "array",
    "list",
    "layout",
    "rank",
    "scalar",
    "job",
    "route",
    "center",
    "crossing",
    "local",
    "handler",
    "opaque-register",
    "module-call",
]


def records(p):
    events = {}
    with (p / "raw.log").open() as src, (p / "events.log").open("w") as normal:
        for line in src:
            if line.startswith("case "):
                phase, file = map(int, line.split()[1:])
            if not line.startswith("region "):
                normal.write(line)
                continue
            _, i, prior, reason, named, shift, *ns = line.split()
            names = [
                "risk",
                "old",
                "read",
                "write",
                "fixed",
                "jumps",
                "atoms",
                "roots",
                "links",
                "flow",
            ]
            data = dict(zip(names, map(int, ns), strict=True))
            key = phase, file, int(i)
            assert key not in events
            data.update(prior=int(prior), reason=reason, named=named, shift=shift)
            events[key] = data
    for r in joined(p):
        key = r["phase"], r["file"], r["i"]
        r.update(events.pop(key))
        yield r
    assert not events


def detail(block):
    rows = {r["i"]: r for r in block}
    trace = {r["i"]: counts for mode, r, counts in measure(block) if mode == "trace"}
    for i, r in rows.items():
        r.update(size=1, work=int(r["route"] in ("body", "prepare")), cost=r["expand"])
        r["body_ns"] = r["expand"] * r["work"]
        assert (r["reason"] == "existing") == (not r["work"])
        r["streak"] = 1
        if r["prior"]:
            old = rows[r["prior"]]
            assert r["prior"] < i and old["reason"] == "ok" and old["risk"] == r["old"]
            assert all(
                old[field] == r[field]
                for field in ("body", "depth", "site", "layout", "flags", "numeric")
            )
            assert rows.get(old["parent"], {}).get("body") == rows.get(
                r["parent"], {}
            ).get("body")
            assert old["i"] < i
            if r["named"] == "match":
                r["streak"] = old["streak"] + 1
                assert all(
                    old[field] == r[field]
                    for field in (
                        "cells",
                        "steps",
                        "ties",
                        "atoms",
                        "flow",
                        "links",
                        "roots",
                    )
                )
        if r["named"] == "match":
            assert r["prior"] and r["reason"] == "ok"
    for i, r in reversed(rows.items()):
        if r["parent"]:
            parent = rows[r["parent"]]
            for field in ("size", "work", "cost", "body_ns"):
                parent[field] += r[field]
    skip = Counter()
    hidden = defaultdict(set)
    for i, r in rows.items():
        if r["reason"] == "existing":
            continue
        mask = r["risk"] | r["old"]
        hit = r["named"] == "match"
        old = rows.get(r["prior"], {})
        no_fixed = hit and not old["fixed"] and not r["fixed"]
        no_write = no_fixed and not r["write"]
        candidate = no_write and not (mask & ~(1 << 7))
        r["strict"] = int(candidate)
        # A completed earlier entry cannot be an ancestor. Only look at
        # data available before expansion when selecting a prediction.
        if old:
            assert old["i"] + old["size"] <= i
            clean = not (old["fixed"] or old["write"] or old["risk"] & ~(1 << 7))
            for mode, keep in (
                ("one", True),
                ("two", old["streak"] >= 2),
                ("four", old["streak"] >= 4),
                ("clean", clean),
                ("clean2", clean and old["streak"] >= 2),
            ):
                if not keep or i < skip[mode]:
                    continue
                # Conservatively ignore records whose source would be hidden
                # by a previous parent prediction. Never search further back.
                depth = {"one": 1, "two": 2, "four": 4, "clean": 1, "clean2": 2}[mode]
                history = old
                for _ in range(depth):
                    if history["i"] in hidden[mode]:
                        break
                    history = rows.get(history["prior"])
                else:
                    skip[mode] = i + r["size"]
                    hidden[mode].update(range(i + 1, i + r["size"]))
                    yield mode, r
        if i in trace:
            assert trace[i] == (1, r["size"], r["work"], r["steps"], r["cost"])
            yield "trace", r
        yield "all", r
        for mode, keep in (
            ("shift", r["shift"] == "match"),
            ("named", hit),
            ("bound", no_fixed),
            ("readonly", no_write),
            ("strict", candidate),
        ):
            if keep and i >= skip[mode]:
                skip[mode] = i + r["size"]
                yield mode, r


def extract(p):
    groups = defaultdict(Counter)
    fields = [
        "phase",
        "mode",
        "file",
        "body",
        "name",
        "start",
        "reason",
        "named",
        "shift",
        "risk",
        "strict",
    ]
    metrics = [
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
    for _, block in groupby(records(p), key=lambda r: (r["phase"], r["file"])):
        for mode, r in detail(list(block)):
            single = mode == "all"
            key = (
                r["phase"],
                mode,
                r["file"],
                r["body"],
                r["name"],
                r["start"],
                r["reason"],
                r["named"],
                r["shift"],
                r["risk"] | r["old"] if r["named"] == "match" else r["risk"],
                r["strict"],
            )
            values = (
                1,
                1 if single else r["work"],
                1 if single else r["size"],
                r["expand"] if single else r["body_ns"],
                r["cells"],
                r["steps"],
                r["ties"],
                r["roots"],
                r["links"],
                r["flow"],
                r["read"],
                r["write"],
                r["fixed"],
                r["jumps"],
                r["atoms"],
            )
            groups[key].update(dict(zip(metrics, values, strict=True)))
    with (p / "regions.csv").open("w") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(fields + metrics)
        for key, c in sorted(groups.items()):
            out.writerow([*key, *(c[k] for k in metrics)])


if __name__ == "__main__":
    extract(Path(sys.argv[1]))
