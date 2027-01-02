"""Compare probe and ordinary solves in one graph family and the same solve_in frame."""
import csv
from collections import Counter, defaultdict
from pathlib import Path
import sys


def process(path):
    side = path.stem
    records, stack = [], []
    stats = defaultdict(Counter)
    wave = case = None
    edges = attempt = active = None
    frames = 0
    for line in path.open():
        op, *d = line.split()
        if op == "CASE":
            case, = d
            last = {}
            work = stats[case]
        elif not case:
            continue
        elif op == "DONE":
            assert not stack and edges is wave is None
            stats["all"].update(work)
            case = None
        elif op == "PUSH":
            frames += 1
            stack.append((d[0], frames))
        elif op == "POP":
            stack.pop()
        elif op == "TRY" and d:
            tried, no_casts, n = map(int, d)
            attempt = 'tried' if tried else 'conversions' if not no_casts else 'unsupported'
            work["attempt"] += 1
        elif op == "SUPPORT":
            attempt = "mixed"
        elif op == "PROPOSE":
            attempt = "rejected"
        elif op == "OWNED_READ":
            work["consumed"] += 1
        elif op == "TAKEN":
            work['taken'] += 1
        elif op == "WAVE":
            wave = Counter()
            active = None
            if [d[i] for i in (0, 1, 3)] == ['0'] * 3 and int(d[2]):
                dict.update(wave, side=side, case=case, reads=int(d[2]), reason=attempt, match="none")
                records.append(wave)
                work["read_probe"] += 1
                active = wave
            attempt = None
        elif op == "READSET":
            family, n, m, prods, elements, top, operators, flags = d
            dict.update(wave, family=family, ports=int(n), pending=int(m), products=int(prods),
                        elements=int(elements), top=int(top), operators=int(operators),
                        flags=flags[1:] or "-")
        elif op == "INPUT":
            wave.setdefault("pairs", []).append(":".join(d[:2]))
            wave['known_owner'] += int(d[2])
            wave['known_product'] += int(d[3])
            wave['fields'] += int(d[5])
        elif op == "ANSWER":
            if active is not None:
                wave["answer"] = d[0]
            wave = None
        elif active is not None and op == "LOOK":
            active['nominal'] += int(d[2])
            active['product'] += int(d[3])
            active['any'] += int(d[4])
        elif active is not None and op in ("RECORD", "CONVERSION"):
            active[op.lower()] += 1
        elif active is not None and op in ("LATER", "DEMAND"):
            active[op.lower()] += int(d[0])
        elif op == "EDGES":
            edges = d[-1][1:].split(",") if d[-1] != "/" else []
        elif op == "G":
            name, family, n, m, probe, decision, _ = d
            work[name] += 1
            if name == "envelope":
                work["model_ports"] += int(n)
                work["model_edges"] += int(m)
            if wave and wave.get('family') == family:
                wave['in_' + name] += 1
            if name != "solve_from":
                continue
            assert len(edges) == int(m)
            if family in last and probe == decision == '0':
                prev, old, outer = last[family]
                if prev and prev.get("family") == family:
                    prev["match"] = ("append" if len(edges) > len(old) and edges[:len(old)] == old
                                     else "same" if edges == old else "other")
                    prev["same_frame"] = int(tuple(stack) == outer)
                    prev["extra_edges"] = len(edges) - len(old)
                    prev["ordered"] = int(edges[len(old):] == prev["pairs"])
                    prev["extra_ports"] = int(n) - prev["ports"]
            last[family] = (wave if decision == '1' else None, edges, tuple(stack))
            edges = None
    assert case is None
    return records, stats


def save(name, cols, rows):
    with (out / (name + ".csv")).open("w") as f:
        table = csv.writer(f, lineterminator="\n")
        table.writerow(cols)
        table.writerows(rows)


out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
data, totals = [], []
cols = """side case reads reason ports pending products elements top operators flags
known_owner known_product fields answer nominal product any record conversion later demand
in_solve_from in_solve_inner in_envelope in_align match same_frame extra_ports extra_edges ordered""".split()
keys = """attempt taken consumed read_probe solve_from solve_inner align envelope model_ports model_edges
snapshot""".split()
for file in sys.argv[2:]:
    path = Path(file)
    records, stats = process(path)
    data.extend([r[c] for c in cols] for r in records)
    totals.extend([path.stem, case, *(w[k] for k in keys)]
                  for case, w in stats.items() if w['attempt'] or w['read_probe'])
save("pairs", cols, data)
save("work", ["side", "case", *keys], totals)
