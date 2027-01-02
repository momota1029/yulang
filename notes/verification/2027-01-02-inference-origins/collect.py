"""Store ordered event sequences once per distinct sequence, without addresses."""
from pathlib import Path
import csv
import sys


def write(path, columns, rows):
    with path.open("w") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(columns.split())
        out.writerows(rows)


def collect(p):
    origins, paths, visits, runs = [], [], [], []
    events, streams = {}, {}
    active = False
    current = None
    for line in (p / "extend.check.events").read_text().splitlines():
        if not line.startswith("op "):
            continue
        _, op, *a = line.split()
        if op == "start":
            assert not active
            active = True
            run = len(runs)
            step, prior, mask, size = map(int, a)
            n = multi = 0
            assert (step, size) in ((43, 651), (10, 259))
            assert mask == 23 * prior
        elif op == "end":
            assert active and current is None and n == int(a[0])
            runs.append((run, step, prior, mask, size, n, multi))
            active = False
        elif op == "origin":
            origins.append((run, *a[:6], " ".join(a[6:]).strip('"')))
        elif op == "path":
            paths.append((run, int(a[0]), int(a[1]), " ".join(a[2:])))
        elif op == "multi":
            multi += 1
        elif op == "visit":
            assert active and current is None and n == int(a[0])
            current = [run, *a]
            n += 1
            guard = [-1] * 7
            seq, local = [], []
        elif op == "prior":
            assert prior and current is not None and guard[0] == -1
            guard = list(map(int, a))
        elif op == "finish":
            assert current is not None
            code = streams.setdefault(tuple(seq), len(streams))
            visits.append((*current, int(a[0]), *guard, code, " ".join(map(str, sorted(local)))))
            current = None
        else:
            assert current is not None, line
            event = line[3:]
            (local if op.startswith("local-") else seq).append(events.setdefault(event, len(events)))
    assert not active and len(runs) == 12
    write(p/"runs.csv", "run step prior mask group visits multi", runs)
    write(p/"origins.csv", "run ordinal key module start end same label", origins)
    write(p/"paths.csv", "run parent child projection", sorted(paths))
    write(p/"visits.csv", "run visit owner module start end published eligible failures unknown external internal residual calls stream local", visits)
    write(p/"events.csv", "id event", ((i, ev) for ev, i in events.items()))
    write(p/"streams.csv", "stream events", ((i, " ".join(map(str, seq))) for seq, i in streams.items()))


if __name__ == "__main__":
    collect(Path(sys.argv[1]))
