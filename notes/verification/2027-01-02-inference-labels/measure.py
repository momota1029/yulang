"""Join the independent timing run to the original, fully executed check."""

import csv
import re
import sys
from collections import Counter, defaultdict
from itertools import groupby
from pathlib import Path

from extract import detail, records

AUDIT = [
    "i",
    "prev",
    "entry",
    "label",
    "delta",
    "status",
    "context",
    "prediction",
    "verdict",
    "labels",
    "loops",
    "exits",
    "events",
    "gate_ns",
    "build_ns",
    "save_ns",
    "named",
    "reads",
    "first",
    "transit",
    "diff",
    "detail",
    "trace",
]
INTS = {
    "i",
    "prev",
    "labels",
    "loops",
    "exits",
    "events",
    "gate_ns",
    "build_ns",
    "save_ns",
    "reads",
    "transit",
    "diff",
    "detail",
}
COST = ["gate_ns", "build_ns", "save_ns"]


def parse(line):
    return {
        k: int(v) if k in INTS else v
        for k, v in zip(AUDIT, line.split()[1:], strict=True)
    }


def write(path, fields, data):
    with path.open("w") as f:
        w = csv.DictWriter(
            f, fieldnames=fields, lineterminator="\n", extrasaction="ignore"
        )
        w.writeheader()
        w.writerows(data)


def measured(p):
    audit = {}
    with (p / "details.log").open() as src, (p / "raw.log").open("w") as dst:
        for line in src:
            if line.startswith("case "):
                phase, file = map(int, line.split()[1:])
            if line.startswith("audit "):
                row = parse(line)
                key = phase, file, row["i"]
                assert key not in audit
                audit[key] = row
            else:
                dst.write(line)
    for (phase, file), g in groupby(records(p), lambda r: (r["phase"], r["file"])):
        block = list(g)
        list(detail(block))
        rows = {r["i"]: r for r in block}
        # Model a cheap admission test. Only an already completed call
        # with a positive label delta can enable a body in this check.
        opens_at = {}
        for i, r in rows.items():
            a = audit.pop((phase, file, i))
            assert r["named"] == a["named"]
            r.update(a)
            unary = (
                r["argc"] == "1"
                and not (r["flags"] & ~((1 << 0) | (1 << 4) | (1 << 6) | (1 << 19)))
                and re.fullmatch(r'\["[^"]*:read-\w+"\]', r["shape"]) is not None
            )
            enabled = opens_at.get(r["body"], i + 1) <= i
            r["filter"] = int(unary) + 2 * int(enabled)
            if r["labels"]:
                end = i + r["size"]
                opens_at[r["body"]] = min(end, opens_at.get(r["body"], end))
            r["source_reads"] = -1
            if r["prev"]:
                old = rows[r["prev"]]
                assert r["prior"] == r["prev"] and old["status"] == "ok"
                assert old["i"] + old["size"] <= i
                r["source_reads"] = old["reads"]
            yield r
    assert not audit


def collect(p):
    fields = [
        "phase",
        "filter",
        "entry",
        "label",
        "delta",
        "status",
        "context",
        "prediction",
        "verdict",
    ]
    metrics = ["visits", "bodies", "body_self_ns", "reads", "transit", *COST]
    census = defaultdict(Counter)
    plans = []
    inline = Counter()
    for r in measured(p):
        if r["why"] in ("make-inline", "inline"):
            inline[
                tuple(
                    r[k]
                    for k in ("phase", "file", "body", "name", "why", "flow", "steps")
                )
            ] += 1
        work = int(r["route"] in ("body", "prepare"))
        key = tuple(r[k] for k in fields)
        census[key].update(
            visits=1,
            bodies=work,
            body_self_ns=work * r["expand"],
            **{k: r[k] for k in metrics[3:]},
        )
        if (
            r["status"] == "ok"
            or r["prev"]
            or r["name"] in ("key_hash", "log_one_plus")
        ):
            plans.append(r)
    names = ["phase", "file", "body", "name", "action", "flows", "steps", "calls"]
    write(
        p / "inline.csv",
        names,
        (dict(zip(names, (*key, n), strict=True)) for key, n in sorted(inline.items())),
    )
    write(
        p / "census.csv",
        fields + metrics,
        (dict(zip(fields, k)) | v for k, v in sorted(census.items())),
    )
    write(
        p / "plans.csv",
        [
            "phase",
            "file",
            "body",
            "name",
            "parent",
            "filter",
            "size",
            "work",
            "body_ns",
            "risk",
            "cells",
            "steps",
            "roots",
            "flow",
            "route",
            "why",
        ]
        + AUDIT
        + ["source_reads"],
        plans,
    )


def controls(p):
    names = [
        line.split(".yu ", 1) for line in (p / "trial.focus").read_text().splitlines()
    ]
    assert len(names) == 17
    rows = []
    for line in (p / "trial.details").read_text().splitlines():
        v = line.split()
        if v[0] == "case":
            name, result = names[int(v[2])]
            bodies = {}
            calls = {}
        elif v[0] == "body":
            bodies[int(v[1])] = v[-3]
        elif v[0] == "audit":
            a = parse(line)
            calls[a["i"]] = a
        elif v[0] == "visit":
            a = calls.pop(int(v[1]))
            rows.append(dict(file=name, name=bodies[int(v[3])], **a))
        elif v[0] == "done" and calls:
            # Failed checks can terminate before the buffered visits are
            # flushed. Keep their observer events without guessing a body.
            assert result.startswith("Err(")
            rows.extend(dict(file=name, name="-", **a) for a in calls.values())
    assert rows
    write(
        p / "controls.csv", ["file", "name"] + [k for k in AUDIT if k not in COST], rows
    )


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    collect(directory)
    controls(directory)
