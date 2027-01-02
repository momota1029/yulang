"""Use actual taken edges. Branches to the next PC and resumed entries differ."""
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import struct
import sys

d, out = (Path(x) for x in sys.argv[1:3])
before, after = (d / ("access-" + v) for v in ("before","after"))
assert after.exists()
bits_only = len(sys.argv) > 3 and sys.argv[3] == "bit"
forward = 1 << 30
mask = forward-1


def count(name):
    file = before / name
    tape = file.with_suffix(".trace").read_text().splitlines()
    code = [line.split()[1:] for line in tape[1:]]
    assert tape[0] == f"session {len(code)}" and len(code) < forward
    pcs = file.with_suffix(".pc").read_bytes()
    events = file.with_suffix(".edges").read_bytes()
    order = [i for i, in struct.iter_unpack("<I",pcs)]
    assert all(not i & forward for i in order)
    for f in before.glob(name + ".*"):
        if f.suffix != ".pc":
            assert f.read_bytes() == (after / f.name).read_bytes(), f
    marked = (after / (name + ".pc")).read_bytes()
    prep = (after / (name + ".prep")).read_bytes()
    retries = {i for i, in struct.iter_unpack("<I", prep)}
    cold = 0
    types = Counter()
    stats, shorter = Counter(), Counter()
    potential = set()
    run = longest = 0
    for n, guard, h, c, ha, ca in struct.iter_unpack("<6I",events):
        op, test, target = code[guard]
        assert op == "Unless"
        target = int(target)
        assert h >= ha and c >= ca
        prev = order[n-1] & mask
        if prev == guard:
            kind = "Unless"
        else:
            assert prev+1 == guard and code[prev][1] == test
            kind = code[prev][0]
            if kind == "Assign":
                kind = "Copy" if code[prev][2] == "-" else "Choose"
            assert kind in ("Copy","Choose","Binary")
        edge = "next" if target == guard + 1 else "transfer"
        match = "end"
        if target < len(code):
            assert order[n] == target
            op = code[target]
            if op[0] == "Assign" and op[2] == test:
                match = "same"
                if n in retries:
                    cold += 1
                else:
                    value = op[3]
                    if value in ("false", "true"):
                        types[value] += 1
                    else:
                        types["cell" if value[0]=="r" and value!="rat" else "literal"] += 1
                    if not bits_only or value in ("false", "true"):
                        run = run+1 if n-1 in potential else 1
                        longest = max(longest, run)
                        potential.add(n)
                        shorter[kind] += 1
            else:
                match = "different" if op[0] == "Assign" else "other"
        else:
            assert target == len(code)
        k = kind, edge, match
        for what, amount in zip(("count","with_handlers","with_choices","unwind","discard"),
                                (1, h>0, c>0, h>ha, c>ca)):
            stats[k,what] += amount
    assert len(marked) == len(pcs)
    for i, (actual,) in enumerate(struct.iter_unpack("<I",marked)):
        assert actual == order[i] | (forward if i in potential else 0), (name,i)
    for k in sorted({k for k,_ in stats}):
        transitions.writerow([name,*k,*(stats[k,what] for what in
            ("count","with_handlers","with_choices","unwind","discard"))])
    # Runs have no intervening dispatch. A following Unless can be
    # consumed by the assignment itself, so the two targets are adjacent.
    lengths = Counter()
    for i in potential:
        if i - 1 in potential:
            continue
        start = i
        while i in potential:
            i += 1
        lengths[i - start] += 1
    assert sum(k * n for k, n in lengths.items()) == len(potential)
    assert max(lengths, default=0) == longest
    for k, n in sorted(lengths.items()):
        runs.writerow([name, k, n, k * n])
    dispatch = sum(i < 1 << 31 for i in order)
    print(name,dispatch,len(events)//24,shorter,longest,cold)
    totals.writerow([name,dispatch,len(events)//24,len(retries),cold,len(potential),dispatch-len(potential),
                     longest,types["false"],types["true"],types["cell"],types["literal"],sha256(pcs).hexdigest(),sha256(events).hexdigest()])


with ((out/"guards.csv").open("w") as f,
      (out/"paths.csv").open("w") as g,
      (out/"chains.csv").open("w") as h):
    runs = csv.writer(h, lineterminator="\n")
    runs.writerow("case length runs targets".split())
    transitions = csv.writer(f, lineterminator="\n")
    transitions.writerow("case producer target test count with_handlers with_choices unwind discard".split())
    totals = csv.writer(g, lineterminator="\n")
    totals.writerow("case dispatch guards retries cold forwarded remaining longest false true cell literal pc_sha256 edge_sha256".split())
    for name in ("math","paper","rows","fit","tiers"):
        count(name)
