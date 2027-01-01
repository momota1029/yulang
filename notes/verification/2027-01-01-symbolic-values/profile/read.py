"""Aggregate nested port events. Run at the repository root after profiling."""

import argparse
from collections import Counter, defaultdict
import csv
import gzip
import io
from pathlib import Path
import re
import subprocess
import tarfile


BASE = "crates/yu-core/src/effect/nominal/syntax/script/"
SURVEY = "notes/verification/2027-01-01-inference-strategy/survey.csv"
TAGS = {
    "L": "literal", "A": "arrow", "Z": "number", "V": "value",
    "K": "callable", "J": "forced_value", "O": "start_output",
    "T": "materialize", "N": "named_input",
}
SCOPES = ("first", "repeat", "no_export", "global")


class Sources:
    """Resolve reported positions against unmodified sources, including columns."""

    def __init__(self, revision):
        data = subprocess.check_output(
            ["git", "archive", revision, "--", BASE + "rows.rs", BASE + "rows", SURVEY]
        )
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:
            self.lines = {
                item.name.removeprefix(BASE): archive.extractfile(item).read().decode().splitlines()
                for item in archive if item.isfile()
            }
        self.reference = {
            (r["input"], r["scope"]): tuple(int(r[k]) for k in ("C", "I", "P"))
            for r in csv.DictReader(self.lines[SURVEY])
        }

    def line(self, loc, word=None):
        path, row, col = loc.rsplit(":", 2)
        source = self.lines[path][int(row) - 1]
        if word:
            rest = source[int(col) - 1:]
            if not re.match(r"(?:\w+::)*" + word + r"\(", rest):
                raise ValueError(f"{loc}: expected a call to {word} in {source!r}")
        return source.strip()


class Trace:
    def __init__(self, events):
        self.inputs = []
        self.components = {}
        self.openings = {}
        self.returns = {}
        self.modes = {}
        self.hits = Counter()
        self.calls = Counter()
        self.uses = Counter()
        stack = []
        for line_number, line in enumerate(events, 1):
            op, *args = line.split()
            if op == "X":
                if stack or args[0] in self.inputs:
                    raise ValueError(f"unexpected input at line {line_number}")
                name = args[0]
                self.inputs.append(name)
                seen = set()
                component = opening = 0
                phase, helpers = "global", ()
                stack.append((component, opening, phase, helpers))
                continue
            if not stack:
                raise ValueError(f"event outside input at line {line_number}")
            if op == "E":
                component, opening, phase, helpers = stack.pop()
                continue
            if op in ("C", "I", "B", "S") or op in TAGS:
                stack.append((component, opening, phase, helpers))
            if op == "C":
                component = len(self.components) + 1
                self.components[component] = (name, args[0])
                phase = "component"
            elif op == "U":
                if not component or component in self.returns or args[0] not in ("0", "1"):
                    raise ValueError(f"bad component return at line {line_number}")
                self.returns[component] = args[0] == "1"
            elif op == "I":
                site, key, direct = args
                opening = len(self.openings) + 1
                nth = "repeat" if key in seen else "first"
                self.openings[opening] = (name, component, site.removeprefix(BASE), nth, direct)
                seen.add(key)
                self.uses[name, key] += 1
            elif op == "M":
                if not opening or opening in self.modes:
                    raise ValueError(f"bad opening branch at line {line_number}")
                self.modes[opening] = args[0]
            elif op == "B":
                phase = "body"
            elif op == "S":
                phase = "solve"
            elif op in TAGS:
                loc = args[0].removeprefix(BASE)
                helpers += ((TAGS[op], loc, ",".join(args[1:])),)
                self.calls["calls", TAGS[op], loc] += 1
            elif op in ("P", "R"):
                loc = args[0].removeprefix(BASE)
                self.hits[name, component, opening, phase, helpers, op, loc] += 1
                for helper, site, _ in helpers:
                    self.calls[op, helper, site] += 1
            else:
                raise ValueError(f"unknown event at line {line_number}: {line!r}")
        if stack or len(self.inputs) != 43 or self.modes.keys() != self.openings.keys():
            raise ValueError("incomplete survey")


def aggregate(sources, trace, out, detail):
    def write(name, labels, records):
        with (out / name).open("w", encoding="utf-8", newline="") as f:
            table = csv.writer(f, lineterminator="\n")
            table.writerow(labels.split())
            table.writerows(records)

    # A nested component may return before its caller. Count successful
    # representatives in entry order, matching the original survey.
    seen = set()
    scope = {0: "global"}
    totals = defaultdict(Counter)
    for c, identity in trace.components.items():
        if trace.returns.get(c):
            scope[c] = "repeat" if identity in seen else "first"
            seen.add(identity)
        else:
            scope[c] = "no_export"
        totals[identity[0], scope[c]]["C"] += 1

    modes = defaultdict(Counter)
    opening_sites = defaultdict(Counter)
    direct_sites = defaultdict(Counter)
    summary = defaultdict(Counter)
    grouped = Counter()
    for i, (name, c, site, nth, prefix) in trace.openings.items():
        mode = trace.modes[i]
        totals[name, scope[c]]["I"] += 1
        modes[nth, mode]["I"] += 1
        opening_sites[site, nth, mode, prefix]["I"] += 1
        summary[name, nth]["I"] += 1

    for (name, c, i, phase, helpers, op, loc), count in trace.hits.items():
        if i:
            _, _, site, nth, prefix = trace.openings[i]
            mode = trace.modes[i]
            modes[nth, mode][op] += count
            opening_sites[site, nth, mode, prefix][op] += count
        else:
            nth = mode = "outside"
        totals[name, scope[c]][op] += count
        summary[name, nth][op] += count
        direct_sites[op, loc]["all"] += count
        direct_sites[op, loc][nth] += count
        if detail:
            chain = ">".join(k for k, _, _ in helpers)
            data = ">".join(k + "=" + v for k, _, v in helpers if v)
            outer = helpers[0][1] if helpers else loc
            grouped[op, scope[c], phase, nth, mode, loc, chain, data, outer, name] += count

    for name in trace.inputs:
        for cat in SCOPES:
            got = tuple(totals[name, cat][k] for k in ("C", "I", "P"))
            expected = sources.reference[name, cat]
            if expected != got:
                raise ValueError(f"{name} {cat}: expected {expected}, got {got}")
    print("All input and component counts agree with survey.csv (C, I, P in 172 groups).")

    for op, word in [("P", "port"), ("R", "row")]:
        items = [(loc, k) for (key, loc), k in direct_sites.items() if key == op]
        items.sort(key=lambda pair: -pair[1]["all"])
        write(word + ".csv", "events first_open repeat_open outside_open file text", (
            (k["all"], k["first"], k["repeat"], k["outside"], loc, sources.line(loc, word))
            for loc, k in items
        ))
        print(word, sum(k["all"] for _, k in items), "calls at", len(items), "checked positions")

    write("sites.csv", "helper calls ports rows file text", (
        (helper, n, trace.calls["P", helper, loc], trace.calls["R", helper, loc],
         loc, sources.line(loc, helper))
        for (op, helper, loc), n in trace.calls.most_common() if op == "calls"
    ))
    write("opening_sites.csv", "site opening mode requested_direct calls ports rows text", (
        (*key, k["I"], k["P"], k["R"], sources.line(key[0]))
        for key, k in sorted(opening_sites.items(), key=lambda pair: -pair[1]["P"])
    ))
    write("open_count.csv", "n_opens n_caches", sorted(Counter(trace.uses.values()).items()))
    write("openings.csv", "opening mode opens ports rows", (
        (*key, k["I"], k["P"], k["R"])
        for key, k in sorted(modes.items(), key=lambda pair: -pair[1]["I"])
    ))
    write("per_input.csv", "input scope C I P R", (
        (name, cat, *(totals[name, cat][k] for k in ("C", "I", "P", "R")))
        for name in trace.inputs for cat in SCOPES
    ))
    write("summary.csv", "input opening opens ports rows", (
        (name, nth, *(summary[name, nth][k] for k in ("I", "P", "R")))
        for name in trace.inputs for nth in ("first", "repeat", "outside")
    ))
    if detail:
        write("parts.csv", "event component phase opening mode immediate helpers detail outer input count",
              ((*key, n) for key, n in grouped.most_common()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision")
    parser.add_argument("events", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--detail", action="store_true", help="also save parts.csv")
    args = parser.parse_args()
    args.output.mkdir()
    sources = Sources(args.revision)
    with gzip.open(args.events, "rt", encoding="utf-8") as f:
        aggregate(sources, Trace(f), args.output, args.detail)


if __name__ == "__main__":
    main()
