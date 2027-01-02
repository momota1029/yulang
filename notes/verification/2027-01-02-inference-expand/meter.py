"""Separate clocks for library code, the loop body, and handler completion."""

import csv
import re
import sys
from pathlib import Path


def records(path):
    for line in path.read_text().splitlines():
        if line.startswith("flow "):
            values = list(map(int, re.findall(r"\d+", line)))
            assert len(values) == 22
            yield values
        else:
            assert line.startswith("case ") or line == "done", line


def extract(p):
    # --sample observes check_at(false). --check interleaves false and true.
    before = list(records(p / "flow.log"))
    after = list(records(p / "on.log"))
    assert len(before) == 86 and len(after) == 172
    times = (p / "flow.time").read_text().splitlines()
    assert len(times) == len(before)
    with (p / "flow.csv").open("w") as f:
        out = csv.writer(f, lineterminator="\n")
        names = ["library", "other", "callback", "inner", "outer"]
        reasons = ["eligible", "pending", "nonunit", "tails", "guard"]
        out.writerow(
            ["phase", "file", "elapsed_ns"]
            + names
            + [v + "_ns" for v in names]
            + [kind + "_" + v for kind in ("inner", "outer") for v in reasons]
        )
        for i, r in enumerate(before):
            tag, phase, file, _cpu, elapsed = times[i].split()
            assert tag == "CASE" and divmod(i, 43) == (int(phase) - 1, int(file))
            assert sum(r[5:10]) <= int(elapsed)
            assert r[3] == sum(r[10:16]) and r[4] == sum(r[16:])
            for start in (10, 16):
                threshold = after[2 * i][start : start + 6]
                assert threshold == [0, *r[start + 1 : start + 5], r[start]], (
                    i,
                    start,
                    r,
                    threshold,
                )
                assert r[start + 5] == 0
            out.writerow([phase, file, elapsed, *r[:15], *r[16:21]])


if __name__ == "__main__":
    extract(Path(sys.argv[1]))
