"""Join recording and ordinary re-solve by step, visit, owner and source range."""
from collections import Counter, defaultdict
from pathlib import Path
import csv
import sys

from collect import write

here = Path(__file__).resolve().parent
previous = here.parent / "2027-01-02-inference-binders"


def read(p, name):
    with (p / f"{name}.csv").open() as f:
        return list(csv.DictReader(f))


def region(old, new, left, right):
    """Track weak-key collisions and changes on either side of a projection."""
    changed = set()
    for i in range(max(len(old), len(new))):
        if i < min(len(old), len(new)) and int(new[i]["same"]) & 1:
            assert old[i]["key"] == new[i]["key"]
            continue
        for table in (old, new):
            if i < len(table):
                changed.add(int(table[i]["key"]))
    for table in (old, new):
        changed.update(k for k, n in Counter(int(t["key"]) for t in table).items() if n > 1)
    edges = defaultdict(set)
    for parent, child, _ in left | right:
        edges[parent].add(child)
        edges[child].add(parent)
    for parent, child, _ in left ^ right:
        changed.update((parent, child))
    stack = list(changed)
    while stack:
        for k in edges[stack.pop()] - changed:
            changed.add(k)
            stack.append(k)
    return changed


def dependencies(seq, writers):
    keys, parents = set(), set()
    counts = Counter()
    for event in seq:
        op, *a = event.split()
        counts[op] += 1
        if op == "read":
            owner, hit = map(int, a)
            if not hit:
                counts["absent"] += 1
            elif owner in writers:
                parents.add(writers[owner])
                counts["prior_reads"] += 1
        elif op in ("lookup", "binding", "cell"):
            counts["miss"] += int(a[0] == "0")
            if op == "binding":
                keys.add(int(a[1]))
        elif op == "name":
            counts["name_miss"] += int(a[-2] == "0")
        elif op in ("unkeyed", "no-cell"):
            continue
        else:
            assert op.split("-")[-1] in ("value", "tail", "item", "stored", "demand", "head"), event
            keys.add(int(a[0]))
    return keys, parents, counts


def tests():
    old = [dict(key=4), dict(key=5)]
    now = [dict(key=4, same=1), dict(key=6, same=0)]
    left = {(5, 7, "arg"), (7, 8, "res")}
    right = {(6, 9, "arg")}
    assert region(old, now, left, right) == {5, 6, 7, 8, 9}
    assert region(old, now[:1], left, set()) == {5, 7, 8}
    assert region(old[:1], now[:1], {(4, 7, "arg")}, {(4, 7, "res")}) == {4, 7}
    assert region(old[:1], now[:1] + [dict(key=4,same=0)], set(), set()) == {4}
    keys, parents, c = dependencies(['lookup 0 "x"', 'binding 0 5', 'read 6 1',
        'read 2 0', 'input-tail 7 11', 'output-head 8 3', 'item 9 3'], {6: 2, 2: 1})
    assert keys == {5, 7, 8, 9} and parents == {2} and c["miss"] == 2 and c["absent"] == 1


def analyze(p):
    tests()
    events = {r["id"]: r["event"] for r in read(p,"events")}
    streams = {r["stream"]: [events[j] for j in r["events"].split()] for r in read(p,"streams")}
    origins, paths, visits = defaultdict(list), defaultdict(set), defaultdict(list)
    for row in read(p, "origins"):
        assert int(row["ordinal"]) == len(origins[row["run"]])
        origins[row["run"]].append(row)
    for r in read(p, "paths"):
        paths[r["run"]].add((int(r["parent"]), int(r["child"]), r["projection"]))
    for r in read(p, "visits"):
        visits[r["run"]].append(r)
    records = {(r["step"], int(r["visit"])): r for r in read(previous,"records")
               if (r["case"], r["step"]) in (("0", "43"), ("2", "10"))}
    runs = read(p, "runs")
    cuts = [r for r in read(previous, "cuts") if r["input"] == "check" and r["at"] == "-1"]
    assert len(runs) == len(cuts) == 12 and len(records) == 91
    saved, rows, changes = {}, [], []
    sources = Counter()
    fields = "visit owner module start end published".split()
    for run, cut in zip(runs, cuts):
        i, step = run["run"], run["step"]
        assert all(run[k] == cut[k] for k in ("prior","mask","group")) and step == cut["cut"]
        assert len(origins[i]) == int(cut["origins"]) and len(visits[i]) == int(run["visits"])
        if run["prior"] == "0":
            assert step not in saved
            saved[step] = i
            continue
        j = saved[step]
        old, new = origins[j], origins[i]
        assert len(visits[i]) == len(visits[j])
        changed = region(old, new, paths[j], paths[i])
        common = {int(r["key"]) for r in new if int(r["same"]) & 1} - changed
        for a, t in enumerate(new):
            if not int(t["same"]) & 1:
                changes.append((i, step, a, old[a]["key"] if a < len(old) else "-", t["key"],
                                t["module"], t["start"], t["end"], t["label"], t["same"]))
        writers, dirty, blocked, causes = {}, set(), set(), {}
        for n, (x, y) in enumerate(zip(visits[j], visits[i])):
            assert int(x["visit"]) == n and all(x[k] == y[k] for k in fields), (x, y)
            rec = records.get((step,n))
            if rec:
                assert rec["eligible"] == y["eligible"] and all(rec[k] == y[k] for k in ("module","start","end"))
            else:
                assert y["eligible"] == "-1"
            seq, now = streams[x["stream"]], streams[y["stream"]]
            local = [events[t] for t in y["local"].split()]
            keys, parents, c = dependencies(seq + local, writers)
            keys2, parents2, _ = dependencies(now, writers)
            keys |= keys2
            parents |= parents2
            direct = bool(keys & changed)
            if direct or parents & dirty:
                dirty.add(n)
            unknown = keys - common - changed
            eligible = y["eligible"] == "1"
            immediate = eligible and all(y[k] == "0" for k in ("failures","unknown","internal","external"))
            projected = (eligible and int(y["failures"]) & 15 == 0 and y["unknown"] == "0"
                         and y["residual"] == "0" and y["calls"] == "1")
            if eligible:
                assert int(y["internal"]) == c["prior_reads"]
            if not projected or n in dirty or seq != now or unknown or parents & blocked:
                blocked.add(n)
            if not eligible:
                reason = "skip"
            elif n in dirty or seq != now or unknown:
                reason = "trace"
            elif y["unknown"] != "0":
                reason = "unindexed"
            elif y["residual"] != "0":
                reason = "upstream"
            elif not projected or n in blocked:
                reason = "other"
            elif immediate:
                reason = "immediate"
            else:
                reason = "projected"
            causes[n] = set().union(*(causes[k] for k in parents))
            if reason == "upstream":
                assert causes[n]
                for k in causes[n]:
                    source = visits[i][k]
                    sources[step,k,source["eligible"],source["module"],source["start"],source["end"]] += 1
            elif n in blocked:
                causes[n] = {n}
            rows.append((i,step,n,y["eligible"],int(seq != now),int(direct),int(n in dirty),
                len(unknown),len(keys),len(parents),c["prior_reads"],int(n not in blocked),reason,
                *(c[k] for k in metrics)))
            if x["published"] == "1":
                writers.setdefault(int(x["owner"]),n)
    write(p/"sources.csv","step visit eligible module start end downstream",
          ((*k,v) for k,v in sorted(sources.items())))
    write(p/"changes.csv","run step ordinal old key module start end label same", changes)
    write(p/"observed.csv","run step visit eligible different direct reached unmapped keys parents prior_reads possible reason "
          + " ".join(metrics),rows)
    assert sum(r[3] == "1" for r in rows) == 491
    counts = []
    reasons = ("skip","trace","unindexed","upstream","other","immediate","projected")
    for step in ("43","10","both"):
        for reason in (*reasons, "eligible", "all"):
            batch = [r for r in rows if (step == "both" or r[1]==step) and
                     (r[12] == reason or reason=="all" or (reason=="eligible" and r[3]=="1"))]
            counts.append((step,reason,len(batch),*(sum(int(r[j]) for r in batch)
                          for j in [4,5,6,7,9,10,11,*range(13,13+len(metrics))])))
    write(p/"counts.csv","step reason visits different direct reached unmapped parents prior_reads possible "
          + " ".join(metrics),counts)


metrics = ("read","absent","name","name_miss","lookup","binding","miss","unkeyed","cell","no-cell",
           "item","value","tail","input-value","input-tail","output-value","output-tail","output-demand",
           "output-head","local-value","local-tail")


if __name__ == "__main__":
    analyze(Path(sys.argv[1]))
