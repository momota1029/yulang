"""Cross-check the 43 individual work traces before adding up savings."""

import csv
import sys
from pathlib import Path


def load(path):
    rows = {}
    with Path(path).open(newline="") as data:
        for row in csv.DictReader(data):
            key = row["case"], row["stage"]
            if key in rows:
                raise ValueError(f"duplicate {key}")
            rows[key] = int(row["events"]), int(row["units"])
    return rows


def check(prior, updated):
    names = {name for name, stage in prior if stage == "ports"}
    assert len(names) == 43
    assert names == {name for name, _ in updated}
    gaps = {}
    for name in names:
        old, count = prior[name, "ports"]
        new, kept = updated[name, "ports"]
        calls, skipped = updated[name, "direct_stage"]
        assert old == count and new == kept and calls == skipped
        assert old == new + skipped, name
        gaps[name] = skipped
    for key, (events, units) in prior.items():
        if key[1] in ("ports", "value_bytes"):
            continue
        after, volume = updated[key]
        assert events == after and volume <= units, key
    print("skipped", sum(gaps.values()), "across", sum(n > 0 for n in gaps.values()))
    print("unchanged", sorted(name for name, n in gaps.items() if not n))


if __name__ == "__main__":
    check(load(sys.argv[1]), load(sys.argv[2]))
