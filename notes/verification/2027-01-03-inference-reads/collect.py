"""Compare scratch-backed predictions and actual recorded visibility use."""

import csv
import sys
from collections import Counter, defaultdict
from itertools import groupby
from pathlib import Path

from extract import detail, records

SK = ["prior", "status", "fixed", "mapped", "shifted", "owners", "writes"]
PK = [
    "plan",
    "outcome",
    "comparison",
    "labels",
    "actions",
    "uses",
    "escapes",
    "enter_ns",
    "end_ns",
    "path",
]


def write(p, cols, rows):
    with p.open("w") as f:
        out = csv.DictWriter(f, cols, lineterminator="\n", extrasaction="ignore")
        out.writeheader()
        out.writerows(rows)


def index(src, raw=None):
    slots = {}
    for line in src:
        tag = line.split(" ", 1)[0]
        if tag == "case":
            phase, file = map(int, line.split()[1:])
        if tag not in ("scratch", "pilot", "audit"):
            if raw is not None:
                raw.write(line)
            continue
        i = int(line.split()[1])
        key = phase, file, i
        item = slots.setdefault(key, {})
        assert tag not in item
        data = line.split()[2:]
        if tag == "audit":
            item[tag] = dict(
                zip(
                    [
                        "old_prediction",
                        "old_verdict",
                        "old_diff",
                        "label",
                        "side",
                        "visible_reads",
                        "first",
                        "transit",
                        "change",
                    ],
                    (
                        data[6],
                        data[7],
                        data[19],
                        data[2],
                        data[3],
                        data[16],
                        data[17],
                        data[18],
                        data[20],
                    ),
                    strict=True,
                )
            )
        else:
            item[tag] = dict(zip(SK if tag == "scratch" else PK, data, strict=True))
    return slots


def rows(p):
    with (p / "details.log").open() as f, (p / "raw.log").open("w") as raw:
        observations = index(f, raw)
    for (phase, file), g in groupby(records(p), lambda r: (r["phase"], r["file"])):
        block = list(g)
        list(detail(block))
        by_id = {r["i"]: r for r in block}
        end = 0
        for r in block:
            key = phase, file, r["i"]
            obs = observations.pop(key)
            scratch = obs["scratch"]
            r.update(obs["audit"])
            for k, v in scratch.items():
                r["s_" + k] = v
            if "pilot" in obs:
                r.update(obs["pilot"])
                if r["comparison"] != "miss":
                    parent = by_id[int(r["plan"])]
                    assert parent["i"] + parent["size"] <= r["i"]
                    assert parent["outcome"] == "ok" and parent["comparison"] == "miss"
                    assert r["i"] >= end
                    end = r["i"] + r["size"]
                    assert parent["body"] == r["body"] and parent["depth"] == r["depth"]
            yield r
    assert not observations


def extract(p):
    groups = defaultdict(Counter)
    raw = []
    pilot = []
    stats = defaultdict(Counter)
    shifted = 0
    for r in rows(p):
        phase = r["phase"]
        if (
            r["name"] in ("numbers", "select_row", "check_label", "incomplete")
            or int(r["s_fixed"])
            and r["named"] == "anchor"
        ):
            raw.append(r)
        if (
            r["old_prediction"] == "ready"
            or r.get("outcome") == "ok"
            or r.get("comparison", "miss") != "miss"
        ):
            pilot.append(r)
        key = (
            phase,
            r.get("outcome", "filtered"),
            r.get("comparison", "none"),
            r["route"],
            r["why"],
        )
        predicted = key[2] not in ("miss", "none")
        stats[key].update(
            calls=1,
            work=r["work"] if predicted else 0,
            body_ns=r["body_ns"] if predicted else 0,
            entry_ns=int(r.get("enter_ns", 0)),
            end_ns=int(r.get("end_ns", 0)),
        )
        if r["route"] not in ("body", "prepare"):
            continue
        key = (phase, r["named"], r["s_status"], bool(int(r["s_fixed"])))
        groups[key].update(bodies=1, self_ns=r["expand"], moved=int(r["s_shifted"]))
        if r["s_status"] == "match" and int(r["s_shifted"]):
            shifted += 1
    prefix = [
        "phase",
        "file",
        "i",
        "body",
        "name",
        "start",
        "parent",
        "route",
        "size",
        "work",
        "body_ns",
        "risk",
        "prior",
        "named",
    ]
    write(
        p / "scratch.csv",
        prefix
        + [
            "read",
            "write",
            "fixed",
            "label",
            "side",
            "visible_reads",
            "first",
            "transit",
            "change",
            *["s_" + k for k in SK],
        ],
        raw,
    )
    write(
        p / "predictions.csv",
        prefix + ["old_prediction", "old_verdict", "old_diff", *PK],
        pilot,
    )
    cols = ["phase", "named", "scratch", "anonymous"]
    write(
        p / "mapping.csv",
        cols + ["bodies", "self_ns", "moved"],
        (dict(zip(cols, k, strict=True)) | v for k, v in sorted(groups.items())),
    )
    print("shifted matches", shifted)

    def summarize():
        for (phase, outcome, comparison, route, why), v in sorted(stats.items()):
            yield dict(
                phase=phase,
                outcome=outcome,
                comparison=comparison,
                route=route,
                why=why,
                **v,
            )

    write(
        p / "census.csv",
        [
            "phase",
            "outcome",
            "comparison",
            "route",
            "why",
            "calls",
            "work",
            "body_ns",
            "entry_ns",
            "end_ns",
        ],
        summarize(),
    )


def fixtures(p):
    names = [s.split(".yu ", 1)[0] for s in (p / "base.focus").read_text().splitlines()]
    assert len(names) == len(set(names)) == 36
    with (p / "compare.details").open() as f:
        data = index(f)
    controls = []
    for (_, file, i), obs in sorted(data.items()):
        if "pilot" in obs:
            controls.append(dict(file=names[file], i=i, **obs["pilot"]))
    write(
        p / "controls.csv",
        ["file", "i", *[k for k in PK if not k.endswith("_ns")]],
        controls,
    )
    checks = [line.split() for line in (p / "count.log").read_text().splitlines()]
    assert all(line[0] == "counts" for line in checks)
    cases = (p / "count.check").read_text().splitlines()
    data = []
    for line, case in zip(checks, cases, strict=True):
        pno, name, public = case.split()[:3]
        data.append([pno, name, public, *line[1:]])
    keys = ["pass", "file", "public", "visits", "attempts", "stores", "skips"]
    write(p / "applied.csv", keys, (dict(zip(keys, row, strict=True)) for row in data))


if __name__ == "__main__":
    root = Path(sys.argv[1])
    extract(root)
    fixtures(root)
