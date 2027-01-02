"""Audit the emitted addresses in an untimed recheck of the same 43 inputs."""

import csv
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path

from collect import SK, write
from collect import rows as calls

p = Path(sys.argv[1])
if sys.argv[2:] == ["paths"]:
    names = [
        row["case"]
        for row in map(json.loads, (p / "pair.jsonl").read_text().splitlines())
        if row["sample"] == 0 and row["build"] == "baseline"
    ]
    assert len(names) == len(set(names)) == 43
    print(*names, sep="\n")
    sys.exit()


def read(filename, phase):
    active = False
    out = {}
    with (p / filename).open() as f:
        for line in f:
            op, *xs = line.split()
            if op == "case":
                active = int(xs[0]) == phase
                file = int(xs[1])
            if active and op in ("region", "visit", "scratch", "origin"):
                key = file, int(xs[0])
                row = out.setdefault(key, {})
                assert op not in row
                row[op] = xs[1:]
    return out


old = read("details.log", 1)
new = read("origin.details", 0)
assert old.keys() == new.keys() and len(old) == 17499
profile = defaultdict(Counter)
by_key = {(r["file"], r["i"]): r for r in calls(p) if r["phase"] == 2}
assert old.keys() == by_key.keys()
rows = []
totals = Counter()
with (p / "scratch.csv").open() as f:
    chosen = {
        (int(r["file"]), int(r["i"])): r for r in csv.DictReader(f) if r["phase"] == "1"
    }
fields = ["overlap", "disagree", "split", "merge", "mapped_uses"]
for key, a in sorted(old.items()):
    b = new[key]
    assert a["visit"] == b["visit"] and a["region"] == b["region"], key
    if b["region"][1] == "existing":
        continue
    trace = dict(zip(fields, b["origin"], strict=True))
    now = dict(zip(SK, b["scratch"], strict=True))
    assert a["scratch"][0] == now["prior"]
    named, before, after = a["region"][2], a["scratch"][1], now["status"]
    alias = trace["split"] != "0" or trace["merge"] != "0"
    consensus = trace["disagree"] == "0"
    totals[named, before, after, alias, consensus] += 1
    call = by_key[key]
    assert (
        str(call["body"]),
        str(call["site"]),
        str(call["parent"]),
        call["route"],
        call["s_status"],
    ) == (a["visit"][1], a["visit"][2], a["visit"][0], a["visit"][8], before)
    if call["name"] in (
        "numbers",
        "for_in",
        "parse",
        "select_row",
        "check_label",
        "incomplete",
    ):
        group = tuple(
            call[key] for key in ("name", "start", "label", "side", "change", "first")
        )
        profile[*group, after, alias, consensus].update(
            bodies=1, self_ns=call["expand"], sends=call["sends"]
        )
    if key in chosen or before == "overlap" or before != after or alias:
        rows.append(
            dict(
                file=key[0],
                i=key[1],
                name=call["name"],
                named=named,
                before=before,
                **now,
                **trace,
            )
        )
assert sum(totals.values()) == 11311
group = ["named", "before", "status", "alias", "consensus"]
write(p / "occurrences.csv", list(rows[0]), rows)
write(
    p / "attribution.csv",
    [*group, "bodies"],
    (dict(zip(group, k, strict=True), bodies=n) for k, n in sorted(totals.items())),
)

keys = [
    "name",
    "start",
    "label",
    "side",
    "change",
    "first",
    "status",
    "alias",
    "consensus",
]
write(
    p / "hot.csv",
    [*keys, "bodies", "self_ns", "sends"],
    (dict(zip(keys, k, strict=True)) | s for k, s in sorted(profile.items())),
)
