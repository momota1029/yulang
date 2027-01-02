"""Preserve each paired observation, using the case index and basename."""

import csv
import json
import sys
from pathlib import Path

p = Path(sys.argv[1])
with (p / "timing.csv").open("w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow(
        [
            "sample",
            "index",
            "name",
            "first",
            "cpu",
            "base_cpu_ns",
            "fixed_cpu_ns",
            "base_wall_ns",
            "fixed_wall_ns",
        ]
    )
    rows = iter(json.loads(l) for l in (p / "pair.jsonl").read_text().splitlines())
    names = []
    for sample in range(4):
        for i in range(43):
            x, y = next(rows), next(rows)
            a, b = sorted([x, y], key=lambda e: e["build"])
            assert (a["build"], b["build"]) == ("baseline", "candidate")
            assert x["build"] == ("candidate" if (sample + i) % 2 else "baseline")
            assert a["sample"] == b["sample"] == sample
            assert a["count"] == b["count"] == 1
            assert a["case"] == b["case"] and a["cpu"] == b["cpu"]
            name = Path(a["case"]).name
            if sample == 0:
                names.append(name)
            assert names[i] == name
            writer.writerow(
                [
                    sample,
                    i,
                    name,
                    x["build"],
                    a["cpu"],
                    a["cpu_ns"],
                    b["cpu_ns"],
                    a["wall_ns"],
                    b["wall_ns"],
                ]
            )
    assert not list(rows)
