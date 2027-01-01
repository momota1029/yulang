"""Reconstruct pending vs direct visits and compare each canonical pass."""
from collections import Counter
import csv
from pathlib import Path
import sys

sides = ("before", "all", "blocks")
sizes = ("word", "blocks")
fields = ("passes seeds inserts duplicate pops direct alone cross copies visits revisits "
          "edges rereads writes rewrites first").split()
root, out = map(Path, sys.argv[1:])
out.mkdir()


def trace(path):
    case = None
    group = None
    for line in path.open():
        tag, _, args = line.rstrip().partition(" ")
        if tag == "CASE":
            assert case is None
            case = args
        elif tag == "END":
            assert group is None
            case = None
        elif case is None:
            continue
        elif tag == "BEGIN":
            assert group is None
            group = "word" if int(args.split(" ", 1)[0]) <= 64 else "blocks"
            c = Counter(passes=1)
            left = 0
            seen = set()
        elif tag == "ENDPASS":
            assert left == 0 and c["inserts"] - c["duplicate"] == c["pops"]
            yield case, group, c
            group = None
        elif tag == "SEED":
            c["seeds"] += 1
            c["inserts"] += 1
        elif tag == "PUT":
            c["inserts"] += 1
            c["duplicate"] += int(args.split()[1])
        elif tag in ("TAKE", "COPY"):
            i, degree = map(int, args.split())
            if tag == "TAKE":
                assert left == 0 and degree > 0
                c["pops"] += 1
            else:
                assert left == 1 and i not in seen
                c["edges"] += 1
                c["rereads"] += repeat
                c["writes"] += 1
                c["first"] += 1
                c["copies"] += 1
                if degree == 0:
                    left = 0
                    continue
                c["direct"] += 1
                c["alone"] += c["inserts"] - c["duplicate"] == c["pops"]
                c["cross"] += sender // 64 != i // 64
            sender = i
            left = degree
            repeat = i in seen
            c["visits"] += 1
            c["revisits"] += repeat
            seen.add(i)
        elif tag == "EDGE":
            _, write, first = map(int, args.split())
            assert left > 0
            left -= 1
            c["edges"] += 1
            c["rereads"] += repeat
            c["writes"] += write
            c["first"] += first
            c["rewrites"] += write - first
        else:
            raise ValueError(line)
    assert case is None and group is None


records = {}
streams = [trace(root / (side + ".events")) for side in sides]
for triple in zip(*streams, strict=True):
    case, size, baseline = triple[0]
    d = records.setdefault(case, {})
    # The restricted variant should behave exactly like one of the others.
    expected = triple[1][2] if size == "blocks" else baseline
    assert triple[2][2] == expected
    for side, (name, group, row) in zip(sides, triple):
        assert (name, group, row["first"]) == (case, size, baseline["first"])
        assert row["visits"] == row["direct"] + row["pops"]
        stats = d.setdefault((side, size), Counter())
        stats.update(row)
        delta = row["edges"] - baseline["edges"]
        stats["longer"] += delta > 0
        stats["shorter"] += delta < 0
        stats["extra"] += max(0, delta)
        stats["saved"] += max(0, -delta)
assert len(records) == 43
fields += ["longer", "shorter", "extra", "saved"]

def write_rows(writer, name, cases, groups):
    for size in groups:
        for side in sides:
            if (size, side) in (("word", "blocks"), ("blocks", "all")):
                continue  # Identical per-pass counts verified above.
            totals = sum((r for d in cases for (s, g), r in d.items()
                          if s == side and size in (g, "both")), Counter())
            if totals["passes"]:
                writer.writerow([name, size, side, *(totals[k] for k in fields)])


# Match seven independent counters from the previous experiment on each input.
old = Path("notes/verification/2027-01-02-inference-upper/seed/passes.csv")
with old.open() as f:
    prior = {r["case"]: r for r in csv.DictReader(f) if r["kind"] == "initial"}
for case, groups in records.items():
    counts = sum((c for (side, _), c in groups.items() if side == "before"), Counter())
    for k in ("passes", "seeds", "visits", "edges", "rereads", "writes", "first"):
        assert counts[k] == int(prior[case][k]), (case, k)

with (out / "work.csv").open("w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow(["case", "size", "side", *fields])
    for name, groups in records.items():
        write_rows(writer, name, [groups], sizes)
    write_rows(writer, "total", records.values(), (*sizes, "both"))
