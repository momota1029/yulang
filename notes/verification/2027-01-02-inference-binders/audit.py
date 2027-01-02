"""Compare occurrence order, ordinal and binder span in independent full solves."""
from pathlib import Path
from collections import Counter
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2027-01-02-inference-signal"))
from stats import read, write


def audit(p):
    events = []
    table = {}
    entries = Counter()
    for line in (p / "audit.check.events").read_text().splitlines():
        op, *args = line.split()
        if op == "cut":
            if args[0] == "0":
                # The two histories have distinct initial key counts.
                group = int(args[3])
            recording = int(args[5]) == 0
        elif op == "binding":
            events.append(tuple(map(int, args)))
        elif op == "writes":
            step, visit, before, limit, veto, clean, valid, count = map(int, args)
            assert count == len(events)
        elif op == "job":
            module, start, end = args[:3]
            target = (group, step, visit, module, int(start), int(end))
            value = (before, limit, tuple(events))
            if recording:
                assert target not in table
                table[target] = value
            events = []
        elif op == "compare":
            assert not recording
            old = table[target]
            entries[(*target, before, limit, int(value == old), int(args[1]))] += 1
    assert not events
    write(p / "audit.csv", [dict(initial=group, step=step, visit=visit, module=module,
          start=start, end=end, before=a, limit=b, same_trace=same, comparison=bits, count=n)
        for (group, step, visit, module, start, end, a, b, same, bits), n in sorted(entries.items())])


def verify(p):
    rows = read(p / "audit.csv")
    def total(test):
        return sum(int(r["count"]) for r in rows if test(r))
    assert total(lambda r: True) == 3557
    assert total(lambda r: r["same_trace"] == "1") == 3557
    assert total(lambda r: r["before"] != r["limit"]) == 121
    assert sum(int(r["count"]) * (int(r["limit"])-int(r["before"])) for r in rows) == 264


if __name__ == "__main__":
    p = Path(sys.argv[1])
    if (p / "audit.check.events").exists():
        audit(p)
    verify(p)
