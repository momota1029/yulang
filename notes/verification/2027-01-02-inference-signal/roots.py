"""Trace potential upstream causes through rejected records. Count each pair once."""
from collections import Counter, defaultdict
from pathlib import Path
import sys

from stats import read, write

prior = Path(__file__).resolve().parent.parent / "2027-01-02-inference-retain"


def cuts(p):
    rows = []
    with (p / "plain.focus.events").open() as f:
        for line in f:
            op, *args = line.split()
            if op == "case":
                case = int(args[1])
            elif op == "cut" and case in (0, 2):
                rows.append(dict(case=case, step=int(args[0]), before=int(args[3])))
    write(p / "cuts.csv", rows)


def upstream(p, src):
    if (p / "plain.focus.events").exists():
        cuts(p)
    keys = {(int(r["case"]), int(r["step"])): int(r["before"]) for r in read(p / "cuts.csv")}
    records = read(prior / "vertices.csv")
    links = read(prior / "links.csv")
    rows, groups = [], []
    for case, recording in ((1, 0), (5, 2)):
        vertices = {(int(v["step"]), int(v["visit"])): v
                    for v in records if int(v["case"]) == case}
        needs = defaultdict(set)
        for edge in links:
            if int(edge["case"]) == case and edge["kind"] == "read":
                source = int(edge["step"]), int(edge["visit"])
                target = int(edge["to_step"]), int(edge["to_visit"])
                assert target < source
                needs[source].add(target)
        roots = {}
        counts = Counter()
        for key, v in sorted(vertices.items()):
            if v["choice"] == "-1":
                continue
            code = int(v["choice"])
            data = (src / "lib/std" / v["module"]).read_bytes()
            body = data[int(v["start"]):int(v["end"])]
            counts[code, b"my $" in body] += 1
            if code == 1:
                assert not int(v["eligible"])
                roots[key] = {key}
            elif code == 5:
                roots[key] = {r for target in needs[key] for r in roots.get(target, set())}
                assert roots[key]
        for code in (0, 1, 5):
            groups.append(dict(case=case, reason=code, containing=counts[code, True],
                               other=counts[code, False]))
        for key, v in vertices.items():
            if v["choice"] != "1":
                continue
            step, visit = key
            data = (src / "lib/std" / v["module"]).read_bytes()
            start = int(v["start"])
            downstream = [rs for other, rs in roots.items() if other != key and key in rs]
            rows.append(dict(case=case, step=step, visit=visit, module=v["module"],
                             line=data[:start].count(b"\n") + 1, start=start, end=v["end"],
                             downstream=len(downstream), exclusive=downstream.count({key}),
                             cut_growth=keys[recording, step + 1] - keys[recording, step]))
    write(p / "roots.csv", rows)
    write(p / "markers.csv", groups)


if __name__ == "__main__":
    upstream(Path(sys.argv[1]), Path(sys.argv[2]))
