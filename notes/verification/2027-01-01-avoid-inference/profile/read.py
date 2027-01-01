"""Attribute allocations once, even across probes sharing a prefix."""

import csv
import gzip
from collections import Counter, defaultdict
from pathlib import Path
import runpy
import sys

REV = "9bfdfa942a5f7d3253d12921233c4c5d3f157758"
PROFILE = Path("notes/verification/2027-01-01-symbolic-values/profile")
helpers = runpy.run_path(str(PROFILE / "read.py"))
BASE, TAGS = helpers["BASE"], helpers["TAGS"]
MARKS = ("domain result direct field item payload public role default column "
         "dispatch diagnostic binding flagged number").split()
HEADS = dict(A="arrow", P="product", L="list", V="variant", S="leaf")
BOUNDS = ["none", "lower", "upper", "both"]
DEGREES = ["isolated", "start", "end", "linear", "fork", "join", "mixed"]
USE = ["observations", "first", "first_probe", "first_decision",
       *HEADS.values(), *BOUNDS, *DEGREES, "free", "free_isolated",
       "free_unmarked", "lower_start", "lower_linear", *MARKS]


def observe(c, head, lower, upper, incoming, outgoing, tags, probe, decision):
    """One call for the first observation at each boundary per allocation."""
    c["first"] += 1
    c["first_probe"] += probe
    c["first_decision"] += decision
    c[HEADS[head]] += 1
    c[BOUNDS[bool(lower) + 2 * upper]] += 1
    if not incoming:
        degree = "start" if outgoing else "isolated"
    elif not outgoing:
        degree = "end"
    elif incoming == 1:
        degree = "linear" if outgoing == 1 else "fork"
    else:
        degree = "join" if outgoing == 1 else "mixed"
    c[degree] += 1
    if head == "S":
        if not lower and not upper:
            c["free"] += 1
            if degree == "isolated":
                c["free_isolated"] += 1
                if not tags:
                    c["free_unmarked"] += 1
        if lower == 1 and not upper and degree in ("linear", "start"):
            c["lower_" + degree] += 1
    while tags:
        c[MARKS[tags.bit_length() - 1]] += 1
        tags ^= 1 << (tags.bit_length() - 1)


def read(events):
    inputs, hits, usage = defaultdict(Counter), defaultdict(Counter), defaultdict(Counter)
    cases = defaultdict(Counter)
    stack, allocations = [], [None]
    seen = {"solve": bytearray(1), "bounds": bytearray(1)}
    remaining = 0
    for line in events:
        op, *args = line.split()
        if op == "F":
            serial, head, lower, upper, inc, out, tags = args
            i = int(serial)
            if not remaining or not 0 < i < len(allocations):
                raise ValueError("unexpected port observation")
            remaining -= 1
            key = allocations[i]
            c = usage[stage, key]
            c["observations"] += 1
            if not seen[stage][i]:
                seen[stage][i] = 1
                observe(c, head, int(lower), int(upper), int(inc), int(out),
                        int(tags), probe, decision)
            continue
        if remaining:
            raise ValueError("incomplete port table")
        if op == "Q":
            stage, size, probing, deciding = args
            remaining, probe, decision = int(size), int(probing), int(deciding)
            inputs[name][stage] += 1
            inputs[name][stage + "_ports"] += remaining
            continue
        if op == "X":
            name, = args
            if stack or name in inputs:
                raise ValueError("unexpected input")
            opening, path, caches = "outside", (), set()
            stack.append((opening, path))
        elif op == "E":
            opening, path = stack.pop()
        elif op in ("C", "I", "B", "S") or op in TAGS:
            stack.append((opening, path))
            if op == "I":
                _, cache, _ = args
                opening = "repeat" if cache in caches else "first"
                caches.add(cache)
                inputs[name]["openings"] += 1
            elif op in TAGS:
                path += ((TAGS[op], args[0].removeprefix(BASE), tuple(args[1:])),)
        elif op == "P":
            caller, serial = args
            if int(serial) != len(allocations):
                raise ValueError("missing or out-of-order port issuance")
            site = caller.removeprefix(BASE)
            chain = ">".join(tag for tag, _, _ in path) or "port"
            owner = path[0][1] if path else site
            key = (site, chain, owner)
            cases[site][name] += 1
            allocations.append(key)
            for visits in seen.values():
                visits.append(0)
            c = hits[key]
            c["ports"] += 1
            c[opening] += 1
            inputs[name]["ports"] += 1
            inputs[name][opening] += 1
            for tag, _, data in path:
                if tag == "literal":
                    c["never" if data == ("1",) else "known"] += 1
                elif tag == "start_output":
                    c["output_" + str(min(2, int(data[0])))] += 1
        elif op not in ("R", "U", "M"):
            raise ValueError(f"unexpected event {op}")
    if stack or remaining or len(inputs) != 43:
        raise ValueError("incomplete survey")
    reached = defaultdict(Counter)
    for i, (site, _, _) in enumerate(allocations[1:], 1):
        reached[site][seen["solve"][i] + 2 * seen["bounds"][i]] += 1
    return inputs, hits, usage, cases, reached


def write(out, name, labels, records):
    with (out / name).open("w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(labels)
        writer.writerows(records)


def verify_inputs(inputs):
    """Cross-check independent per-input work counters for this revision."""
    metrics = {"ports": ("ports",), "open": ("openings",),
               "solves": ("solve", "solve_ports"), "checks": ("bounds", "bounds_ports")}
    reference = PROFILE.parents[1] / "2027-01-01-structural-cut/final.csv"
    with reference.open(encoding="utf-8") as f:
        rows = {(r["case"], r["stage"]): (int(r["events"]), int(r["units"]))
                for r in csv.DictReader(f)}
    for case, counts in inputs.items():
        for stage, fields in metrics.items():
            actual = tuple(counts[k] for k in fields)
            expected = rows[case, stage][:len(fields)]
            if actual != expected:
                raise ValueError(f"{case} {stage}: {actual} differs from {expected}")


def main(out):
    sources = helpers["Sources"](REV)
    with gzip.open(out / "events.gz", "rt", encoding="utf-8") as events:
        inputs, hits, usage, cases, reached = read(events)
    summary = "ports first repeat outside openings solve solve_ports bounds bounds_ports".split()
    write(out, "inputs.csv", ["input", *summary],
          ((case, *(c[k] for k in summary)) for case, c in inputs.items()))
    quantities = "ports first repeat outside never known output_0 output_1 output_2".split()
    by_site, uses = defaultdict(Counter), defaultdict(Counter)
    for key, data in hits.items():
        site, chain, owner = key
        sources.line(site, "port")
        by_site[site].update(data)
        for stage in ("solve", "bounds"):
            uses[stage, site].update(usage[stage, key])
    keys = sorted(hits, key=lambda k: (-hits[k]["ports"], k))
    sites = sorted(by_site, key=lambda s: (-by_site[s]["ports"], s))
    write(out, "ports.csv", [*quantities, "site", "source"],
          ((*(by_site[s][q] for q in quantities), s, sources.line(s)) for s in sites))
    big = ["stationarity", "regression", "pcatools"]
    coverage = []
    for site in sites:
        c = cases[site]
        other = [c[name] for name in c if name not in big]
        n = by_site[site]["ports"]
        assert n == sum(c.values()) == sum(reached[site].values())
        coverage.append([site, n, len(c), *(c[name] for name in big), sum(other), len(other),
                         *(reached[site][i] for i in range(4))])
    write(out, "coverage.csv", ["site", "ports", "inputs", *big, "other", "other_inputs",
                               "neither", "solve_only", "bounds_only", "both"], coverage)
    write(out, "origins.csv", [*quantities, "site", "helpers", "outer", "source"],
          ((*(hits[k][q] for q in quantities), *k, sources.line(k[2])) for k in keys))
    for stage in ("solve", "bounds"):
        write(out, stage + ".csv", ["site", "ports", *USE],
              ((s, by_site[s]["ports"], *(uses[stage, s][q] for q in USE)) for s in sites))
        total = sum((uses[stage, s] for s in sites), Counter())
        assert total["observations"] == sum(c[stage + "_ports"] for c in inputs.values())
        for partition in (HEADS.values(), BOUNDS, DEGREES):
            assert sum(total[q] for q in partition) == total["first"]
    write(out, "by-helper.csv", ["stage", "site", "helpers", "outer", "ports", *USE],
          ((s, *k, hits[k]["ports"], *(usage[s, k][q] for q in USE))
           for s in ("solve", "bounds") for k in keys))
    n = sum(c["ports"] for c in inputs.values())
    verify_inputs(inputs)
    print(f"{len(inputs)} inputs, {n} ports at {len(sites)} verified call sites.")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
