"""Summarize the untimed diagnostic events. No pointer or source text is needed."""
from collections import Counter
from pathlib import Path
import csv
import sys

modes = ("plain", "notify", "memo", "both", "shadow")
metrics = """plans records keys edges binds resolved watches seeded sent pushes unwatched
             guards hits early mismatch checks scan accept write seed ordered saved reject_saved
             owners reused inputs skipped""".split()


def count(lines):
    c = Counter()
    for line in lines:
        event, *args = line.split()
        if event == "plan":
            c["plans"] += 1
            for k, x in zip(("records", "keys", "edges"), args, strict=True):
                c[k] += int(x)
        elif event == "bound":
            c["binds"] += 1
            for k, x in zip(("resolved", "watches", "seeded"), args, strict=True):
                c[k] += int(x)
        elif event == "sent":
            c["sent"] += 1
            c["pushes"] += int(args[0])
        elif event == "unwatched":
            c["unwatched"] += 1
        elif event == "guard":
            n = int(args[0])
            c["guards"] += 1
            c["early"] += n in (1, 2, 3)
            c["hits"] += n == 0
            c["mismatch"] += n == 5
        elif event == "decision":
            origin, reason, probes = args
            assert origin in ("scan", "seed", "write", "accept")
            c["checks"] += 1
            c[origin] += 1
            c["ordered"] += int(probes)
            if origin != "scan":
                c["saved"] += int(probes)
                c["reject_saved"] += int(probes) if int(reason) else 0
        elif event == "owners_check":
            reuse, lookups = map(int, args)
            c["owners"] += 1
            c["reused"] += reuse
            c["inputs"] += lookups
            c["skipped"] += reuse * lookups
    assert c["guards"] == c["early"] + c["checks"]
    assert c["checks"] == c["accept"] + c["scan"] + c["seed"] + c["write"]
    assert c["hits"] <= c["owners"]
    return [c[k] for k in metrics]


def extract(p):
    with (p / "events.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["input", "mode", *metrics])
        for name in ("check", "focus", "extra", "rename", "report"):
            for mode in modes:
                lines = (p / f"{mode}.{name}.events").read_text().splitlines()
                w.writerow([name, mode, *count(lines)])
                if name == "focus":
                    starts = [i for i, line in enumerate(lines) if line.startswith("case ")]
                    assert len(starts) == 6
                    for i, (a, b) in enumerate(zip(starts, starts[1:] + [len(lines)])):
                        w.writerow([f"focus{i}", mode, *count(lines[a:b])])


def verify(p):
    with (p / "events.csv").open() as f:
        rows = list(csv.DictReader(f))
    data = {(r["input"], r["mode"]): {k: int(r[k]) for k in metrics} for r in rows}
    assert len(rows) == len(data) == 11 * len(modes)
    for name in {n for n, _ in data}:
        assert data[name, "both"] == data[name, "shadow"]
        for mode in modes:
            r = data[name, mode]
            for k in metrics:
                control = "both" if (
                    (mode == "notify" and k not in ("skipped", "reused")) or
                    (mode == "memo" and k in ("skipped", "reused")) or
                    mode in ("shadow", "both")
                ) else "plain"
                assert r[k] == data[name, control][k], (name, mode, k)
            for k in ("guards", "hits", "early", "mismatch", "ordered", "checks", "owners", "inputs"):
                assert r[k] == data[name, "plain"][k]
    for m in modes:
        for k in metrics:
            assert data["focus", m][k] == sum(data[f"focus{i}", m][k] for i in range(6))
    assert data["check", "plain"]["guards"] == 3557
    assert data["check", "plain"]["hits"] == 3229


if __name__ == "__main__":
    p = Path(sys.argv[1])
    if (p / "plain.check.events").exists():
        extract(p)
    verify(p)
