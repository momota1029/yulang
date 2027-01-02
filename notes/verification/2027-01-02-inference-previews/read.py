"""Count actual collection work. Require agreement even on rejected trials."""
from collections import Counter, defaultdict
from pathlib import Path
import csv
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
summary = defaultdict(Counter)
attempts = []
expected = None
fields = ['expr', 'revisit', 'port', 'row', 'component', 'solve', 'snapshot']


def activity(op, args):
    if op == "G":
        return {"solve_from": "solve", "snapshot": "snapshot"}.get(args[0])
    return {"PORT": "port", "ROW": "row", "C": "component", "E": "expr"}.get(op)


for path in sys.argv[2:]:
    side = Path(path).stem
    case = search = None
    records = []
    for line in open(path):
        op, *d = line.split()
        if op == "CASE":
            assert case is None
            case, = d
            hits = set()
            work = summary[side, case]
        elif case is None:
            continue
        elif op == "DONE":
            assert search is None
            summary[side, "all"].update(work)
            case = None
        elif op == "SEARCH":
            assert search is None
            search = tuple(d)
            pos, size, cell, top, initial, miss = d
            work['searches'] += 1
            number = 0
            users = []
            batch = Counter()
            start = saved = 0
            control = None
            records.append((case, op, search))
        elif op == "USER":
            assert search
            users.append(d[0])
        elif op == "MIDPOINT":
            work["midpoints"] += 1
        elif op == "REUSED":
            start, saved = map(int, d)
        elif op == "SOLVING":
            assert search and control is None
            control = tuple(d)
        elif op == "CHECK":
            end, answer, ports, has_top, missed = d
            end = int(end)
            if not number:
                assert end == int(size)
                full = users
                work['failed_full'] += answer != "Some(true)"
            assert control and full[start:end] == users
            number += 1
            work.update(trials=1, users=len(users), skipped=start,
                        resumed=int(start > 0), saved=saved)
            for key in fields:
                work["in_" + key] += batch[key]
            attempts.append([side, case, pos, cell, number, start, end, saved,
                             *control, answer, ports, has_top, missed,
                             *(batch[k] for k in fields)])
            records.append((case, pos, full[:end], control, tuple(d)))
            users = []
            batch = Counter()
            start = saved = 0
            control = None
        elif op == "RESULT":
            assert search and number > 0
            search = None
            records.append((op, tuple(d)))
        elif op in ("CAST", "APPLY", "APPLIED"):
            records.append((case, op, tuple(d)))
        else:
            key = activity(op, d)
            if not key:
                continue
            revisit = op == "E" and d[0] in hits
            if op == "E":
                hits.add(d[0])
            work[key] += 1
            work['revisit'] += revisit
            if search:
                batch[key] += 1
                batch['revisit'] += revisit
    assert case is None
    if expected is None:
        expected = records
    assert records == expected, side


def report(name, header, rows):
    with (out / (name + ".csv")).open("w") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(header)
        table.writerows(rows)


columns = [*fields, 'searches', 'failed_full', 'trials', 'users', 'skipped',
           'resumed', 'saved', 'midpoints', *('in_' + k for k in fields)]
report("counts", ["variant", "case", *columns],
       ([s, name, *(w[k] for k in columns)] for (s, name), w in summary.items()
        if w['searches']))
report("attempts", ["variant", "case", "binding", "cell", "trial", "from", "to", "saved",
                    "dots", "missed_before", "waiting", "invalid", "missing", "result",
                    "ports_after", "has_top", "missed_after", *fields], attempts)
