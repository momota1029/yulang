"""Reorder only named map fields in the verbose comparison, never lists."""
from collections import Counter
import csv
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2027-01-02-inference-cuts"))
import order

order.names = ("entries", "calls", "bodies", "by_receiver")


def self_test():
    assert order.ordered('X { entries: {"b": 1, "a": 0} }') == 'X { entries: {"a": 0, "b": 1} }'
    assert order.ordered('X { by_receiver: {B: [2, 1], A: 9} }') == 'X { by_receiver: {A: 9, B: [2, 1]} }'
    for key in ("unknown", "positions"):
        assert order.ordered(f'X {{ {key}: {{B: 1, A: 2}} }}') != f'X {{ {key}: {{A: 2, B: 1}} }}'
    assert order.ordered('["b", "a"]') != order.ordered('["a", "b"]')


def compare(p):
    counts = Counter()
    raw = Counter()
    pairs = Counter()
    changed = Counter()
    remaining = Counter()
    pending = Counter()
    seen = Counter()
    with (p / "audit.check.events").open() as f:
        for line in f:
            if line.startswith("attempt "):
                new = int(line.split()[4]) > 0
            elif line.startswith("detail\t"):
                _, kind, x, y = line.rstrip("\n").split("\t")
                pending[kind] += 1
                a, b = order.ordered(x), order.ordered(y)
                if a != b:
                    changed[kind] += 1
                    if changed[kind] <= 2:
                        i = next((i for i,(c,d) in enumerate(zip(a,b)) if c != d), min(len(a),len(b)))
                        print(kind, a[max(0,i-60):i+80], b[max(0,i-60):i+80], file=sys.stderr)
            elif line.startswith("compare "):
                mask = int(line.split()[2])
                assert bool(pending) == (mask != 127)
                assert set(pending) <= {"input", "output", "local", "arguments", "other"}
                assert bool(pending["input"]) == (not (mask & 2))
                assert bool(pending["output"]) == (not (mask & 16))
                assert bool(pending["local"]+pending["arguments"]+pending["other"]) == (not (mask & 32))
                for k in ("all", "append" if new else "unchanged"):
                    counts[k] += 1
                    raw[k] += mask != 127
                    remaining[k] += bool(changed)
                    for kind, n in pending.items():
                        pairs[k,kind] += n
                    seen[k] += sum(changed.values())
                pending.clear()
                changed.clear()
    assert not pending
    with (p / "detail.csv").open("w") as out:
        w = csv.writer(out, lineterminator="\n")
        kinds = ("input", "output", "local", "arguments", "other")
        w.writerow(("subset", "answers", "raw_different", *kinds, "remaining_pairs", "remaining_answers"))
        for k in ("all", "append", "unchanged"):
            w.writerow((k, counts[k], raw[k], *(pairs[k,t] for t in kinds), seen[k], remaining[k]))


def verify(p):
    with (p / "detail.csv").open() as f:
        data = {r["subset"]: r for r in csv.DictReader(f)}
    assert int(data["all"]["answers"]) == 3557
    assert int(data["append"]["answers"]) == 121
    for k,v in data["all"].items():
        if k != "subset":
            assert int(v) == int(data["append"][k]) + int(data["unchanged"][k])


if __name__ == "__main__":
    self_test()
    if len(sys.argv) > 1:
        p = Path(sys.argv[1])
        if (p / "audit.check.events").exists():
            compare(p)
        verify(p)
