"""Count dictionary work separately for ordinary and constructed programs."""

import csv
from pathlib import Path
import sys


def load(path):
    result = {}
    with path.open() as data:
        for row in csv.DictReader(data):
            values = result.setdefault(row["case"], {})
            assert row["stage"] not in values
            values[row["stage"]] = int(row["events"]), int(row["units"])
    for counts in result.values():
        assert set(counts) == {"old", "new", "distinct", "incremental", "merged", "group_waves"}
        assert counts["old"][0] == counts["new"][0] == counts["merged"][0]
        assert counts["merged"][1] == counts["group_waves"][1] or (
            counts["old"][0] > counts["incremental"][0] + counts["distinct"][0]
        )
    return result


def items(counts):
    # The new worklist seeds a carrier directly without checking its
    # known liveness. Count each such seed once like an old root visit.
    return counts["old"][1], counts["new"][1] + counts["incremental"][1]


def summarize(name, rows):
    def total(stage, column=0):
        return sum(data[stage][column] for data in rows.values())
    old, new = map(sum, zip(*(items(c) for c in rows.values())))
    print(name, len(rows), "old", old, "new", new, "change", (new-old)*100/old if old else 0)
    print("groups", total("old"), "distinct", total("distinct"),
          "incremental", total("incremental"), "group_waves", total("group_waves"),
          "requests absorbed", total("merged", 1))
    for relation in [int.__lt__, int.__eq__, int.__gt__]:
        print(relation.__name__, sum(relation(*items(row)) for row in rows.values()))
    print("largest reductions", sorted(((items(c)[0] - items(c)[1], s)
                                        for s, c in rows.items()), reverse=True)[:5])


if __name__ == "__main__":
    rows = load(Path(sys.argv[1]))
    basic = {name: c for name, c in rows.items() if not name.startswith("joint_")}
    extra = {name: c for name, c in rows.items() if name.startswith("joint_")}
    assert len(basic) == 43 and len(extra) == 120
    summarize("ordinary", basic)
    summarize("extra", extra)
    for depth in (1, 2, 3, 5, 8, 13, 21, 32):
        print(depth, *items(extra[f"joint_{depth:02}_div_int"]))
