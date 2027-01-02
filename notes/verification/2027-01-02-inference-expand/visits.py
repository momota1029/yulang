"""Join the two traces by file and call order. All IDs are local to a check."""

import csv
import sys
from collections import Counter, defaultdict
from pathlib import Path


def read(path):
    result = {}
    current = None
    for line in path.read_text().splitlines():
        if line.startswith("case "):
            assert current is None
            phase, file = map(int, line.split()[1:])
            current = phase, file
            assert current not in result
            bodies, shapes, calls = {}, {}, {}
        elif line == "done":
            assert current is not None
            assert sorted(calls) == list(range(1, len(calls) + 1))
            result[current] = bodies, shapes, calls
            current = None
        elif line.startswith("body "):
            path, start, end, name, argc, refs = line.split(" ", 2)[-1].rsplit(" ", 5)
            bodies[int(line.split()[1])] = (
                Path(path).name,
                start,
                end,
                name,
                argc,
                refs,
            )
        elif line.startswith("shape "):
            _, num, value = line.split(" ", 2)
            shapes[int(num)] = value
        else:
            op, i, *rest = line.split()
            assert op in ("visit", "clock") and int(i) not in calls, line
            calls[int(i)] = rest
    assert current is None
    assert sorted(result) == [(p, i) for p in (1, 2) for i in range(43)]
    return result


def joined(p, prefix=""):
    events = read(p / (prefix + "events.log"))
    times = read(p / (prefix + "clock.log"))
    for (phase, file), (bodies, shapes, calls) in sorted(events.items()):
        clock = times[phase, file][2]
        assert clock.keys() == calls.keys()
        parents = Counter(int(row[0]) for row in calls.values())
        seen, layouts = set(), set()
        for i, r in sorted(calls.items()):
            parent, body, site, layout, numeric, flags, depth = map(int, r[:7])
            cls, route, why, out = r[7:11]
            assert parent < i and r[7:10] == clock[i][:3], (phase, file, i, r, clock[i])
            cells, steps, sends, ties = map(int, r[11:])
            dag, erased, lookup, setup, run, result, save = map(int, clock[i][3:])
            origin, start, end, name, argc, refs = bodies[body]
            shape = shapes[layout]
            repeat = int(body in seen)
            seen.add(body)
            key = body, layout, flags, numeric
            same = int(key in layouts)
            layouts.add(key)
            leaf = int(not parents[i])
            expand = erased + lookup + setup + run + result + save
            yield {
                "phase": phase,
                "file": file,
                "i": i,
                "parent": parent,
                "body": body,
                "site": site,
                "layout": layout,
                "numeric": numeric,
                "flags": flags,
                "depth": depth,
                "cls": cls,
                "route": route,
                "why": why,
                "out": out,
                "cells": cells,
                "steps": steps,
                "sends": sends,
                "ties": ties,
                "dag": dag,
                "erased": erased,
                "lookup": lookup,
                "setup": setup,
                "run": run,
                "result": result,
                "save": save,
                "origin": origin,
                "start": start,
                "end": end,
                "name": name,
                "argc": argc,
                "refs": refs,
                "shape": shape,
                "repeat": repeat,
                "same": same,
                "leaf": leaf,
                "expand": expand,
                "same_ns": same * expand,
            }


def aggregate(rows):
    fields = [
        "phase",
        "file",
        "body",
        "origin",
        "start",
        "end",
        "name",
        "argc",
        "refs",
        "cls",
        "route",
        "why",
        "out",
        "flags",
    ]
    metrics = [
        "repeat",
        "same",
        "leaf",
        "cells",
        "steps",
        "sends",
        "ties",
        "dag",
        "erased",
        "lookup",
        "setup",
        "run",
        "result",
        "save",
        "same_ns",
    ]
    groups = defaultdict(Counter)
    for r in rows:
        key = tuple(r[k] for k in fields)
        groups[key].update({k: r[k] for k in metrics})
        groups[key]["n"] += 1
    yield fields + ["n"] + metrics
    for key, g in sorted(groups.items()):
        yield list(key) + [g["n"]] + [g[k] for k in metrics]


def slowest(rows):
    index = {(r["phase"], r["file"], r["i"]): r for r in rows}
    fields = [
        "phase",
        "file",
        "i",
        "parent",
        "origin",
        "name",
        "start",
        "site",
        "cls",
        "route",
        "why",
        "cells",
        "steps",
        "run",
    ]
    yield fields + ["parent_origin", "parent_name"]
    for phase in (1, 2):
        selected = [r for r in rows if r["phase"] == phase]
        for r in sorted(selected, key=lambda r: -r["run"])[:20]:
            parent = index.get((phase, r["file"], r["parent"]), {})
            yield [r[k] for k in fields] + [
                parent.get("origin", ""),
                parent.get("name", ""),
            ]


if __name__ == "__main__":
    p = Path(sys.argv[1])
    rows = list(joined(p))
    for file, source in [("profile", aggregate), ("slowest", slowest)]:
        with (p / (file + ".csv")).open("w") as f:
            csv.writer(f, lineterminator="\n").writerows(source(rows))
