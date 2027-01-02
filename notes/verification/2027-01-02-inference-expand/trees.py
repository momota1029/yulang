"""Count maximal repeated subtrees in the *observed* calls. No runtime cache."""

import csv
import sys
from collections import Counter, defaultdict
from itertools import groupby
from pathlib import Path

from visits import joined

METRICS = ("roots", "calls", "bodies", "steps", "expand_ns")


def measure(visits):
    rows = {r["i"]: r for r in visits}
    children = defaultdict(list)
    for i, r in rows.items():
        children[r["parent"]].append(i)
    # A site's byte offset alone is ambiguous across different source files.
    # The enclosing named call is only an approximation of the lexical owner,
    # since a callback may originate outside that call.
    keys, seen, depth = {}, set(), []
    full, size, bodies, cost, quiet = {}, {}, {}, {}, {}
    pool = {}
    for i, r in reversed(rows.items()):
        base = r["body"], r["layout"], r["numeric"], r["flags"]
        site = base, rows.get(r["parent"], {}).get("body", 0), r["site"]
        trace = (
            site,
            r["depth"],
            r["cls"],
            r["route"],
            r["why"],
            r["out"],
            r["cells"],
            r["steps"],
            r["sends"],
            r["ties"],
            tuple(full[j] for j in children[i]),
        )
        full[i] = pool.setdefault(trace, len(pool))
        keys[i] = {
            "shape": base,
            "site": site,
            "depth": (site, r["depth"]),
            "trace": full[i],
            "quiet": full[i],
        }
        quiet[i] = not (r["sends"] or r["ties"]) and all(quiet[j] for j in children[i])
        size[i] = 1 + sum(size[j] for j in children[i])
        bodies[i] = int(r["route"] in ("body", "prepare")) + sum(
            bodies[j] for j in children[i]
        )
        cost[i] = r["expand"] + sum(cost[j] for j in children[i])
    assert sum(cost[j] for j in children[0]) == sum(r["expand"] for r in visits)
    # Assign hits only after the first *complete* visit. Use preorder IDs to
    # select the outermost hits, so no descendant gets counted twice.
    for mode in ("shape", "site", "depth", "trace", "quiet"):
        seen.clear()
        skip = 0
        for i, r in rows.items():
            while depth and depth[-1] + size[depth[-1]] <= i:
                seen.add(keys[depth.pop()][mode])
            assert r["parent"] == (depth[-1] if depth else 0)
            depth.append(i)
            if (
                i < skip
                or keys[i][mode] not in seen
                or r["route"] not in ("body", "prepare")
                or (mode == "quiet" and not quiet[i])
            ):
                continue
            skip = i + size[i]
            yield mode, r, (1, size[i], bodies[i], r["steps"], cost[i])
        depth.clear()
    # A collision is observable after the call. Count all actual body visits,
    # including the first, and distinguish singleton sites from repeated sites.
    variants = defaultdict(set)
    counts = Counter()
    for i, r in rows.items():
        if r["route"] in ("body", "prepare"):
            key = keys[i]["depth"]
            variants[key].add(full[i])
            counts[key] += 1
    counted = set()
    for i, r in rows.items():
        if r["route"] not in ("body", "prepare"):
            continue
        key = keys[i]["depth"]
        kind = (
            "mixed"
            if len(variants[key]) > 1
            else "unique"
            if counts[key] == 1
            else "stable"
        )
        yield kind, r, (int(key not in counted), 1, 1, 0, r["expand"])
        counted.add(key)


def extract(p):
    groups = defaultdict(Counter)
    for _, block in groupby(joined(p), key=lambda r: (r["phase"], r["file"])):
        for mode, r, values in measure(list(block)):
            key = (r["phase"], mode, r["file"])
            if mode in ("trace", "quiet"):
                key += (r["body"], r["name"], r["start"])
            else:
                key += (0, "-", 0)
            groups[key].update(dict(zip(METRICS, values)))
    with (p / "trees.csv").open("w") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["phase", "mode", "file", "body", "name", "start", *METRICS])
        for key, row in sorted(groups.items()):
            out.writerow([*key, *(row[k] for k in METRICS)])


if __name__ == "__main__":
    extract(Path(sys.argv[1]))
