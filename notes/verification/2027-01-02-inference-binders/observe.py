"""Match visits, including rejection reasons and the ordinal of every binding."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2027-01-02-inference-signal"))
from stats import read, write

modes = ("plain", "gate", "extend", "verify", "witness")
sets = ("check", "focus", "extra", "rename", "report", "order")


def parse(path):
    records, events, decisions = [], [], []
    pending = []
    case = -1
    for line in path.read_text().splitlines():
        op, *args = line.split()
        if op == "case":
            case = int(args[1])
        elif op == "binding":
            step, visit, ordinal, fresh, local, start, end = map(int, args)
            pending.append(dict(case=case, step=step, visit=visit, ordinal=ordinal, fresh=fresh,
                                local=local, head_start=start, head_end=end))
        elif op == "writes":
            step, visit, before, limit, veto, clean, valid, n = map(int, args)
            assert len(pending) == n
            record = dict(case=case, step=step, visit=visit, before=before, limit=limit,
                          veto=veto, clean=clean, valid=valid, events=n)
            if valid:
                assert [e["ordinal"] for e in pending if e["fresh"]] == list(range(before, limit))
        elif op == "safe":
            eligible = int(args[1])
        elif op == "job":
            module, start, end = args[:3]
            assert eligible == int(args[4])
            record.update(module=module, start=int(start), end=int(end), eligible=eligible)
            for e in pending:
                assert (e["step"], e["visit"]) == (record["step"], record["visit"])
                events.append(dict(**e, module=module))
            records.append(record)
            pending = []
        elif op == "guard":
            reason, captures, module, start, end, flags = args
        elif op == "attempt":
            step, visit, before, added, result = map(int, args)
            assert result == int(reason)
            decisions.append(dict(case=case, step=step, visit=visit, module=module, start=int(start),
                                  end=int(end), before=before, added=added, reason=result, confirmed=0))
        elif op == "confirmed":
            step, visit, before, limit = map(int, args)
            d = decisions[-1]
            assert (step, visit, before, limit-before, 0) == tuple(
                d[k] for k in ("step", "visit", "before", "added", "reason"))
            d["confirmed"] = 1
    assert not pending
    return records, events, decisions


def compare(rows):
    old, gate, new, verify, witness = rows
    assert new == verify
    for other in (old, gate, witness):
        for k in ("case", "step", "visit", "module", "start", "end", "before", "added"):
            assert new[k] == other[k], (k, new, other)
    return dict(**{k: old[k] for k in old if k not in ("reason", "confirmed")},
                plain=old["reason"], gate=gate["reason"], extend=new["reason"],
                witness=witness["reason"], confirmed=witness["confirmed"])


def summarize(name, rows):
    def tally(mode, reason):
        return sum(int(r[mode]) == reason for r in rows)
    hits = [r for r in rows if not int(r["extend"])]
    return dict(input=name, guards=len(rows), plain=tally("plain", 0), gate=tally("gate", 0),
                extend=len(hits), direct=sum(int(r["added"]) > 0 for r in hits),
                keys=sum(int(r["added"]) for r in hits),
                confirmed=sum(int(r["confirmed"]) for r in rows),
                recovered=sum(int(r["plain"]) == 5 and not int(r["added"]) for r in hits),
                lost=sum(not int(r["plain"]) and int(r["extend"]) != 0 for r in rows),
                old5=tally("plain", 5), new5=tally("extend", 5),
                **{f"reason{i}": tally("extend", i) for i in (1, 2, 3, 4, 6, 7)})


def extract(p):
    results = []
    cuts = []
    for name in sets:
        for line in (p / f"extend.{name}.events").read_text().splitlines():
            if line.startswith("cut "):
                cut, at, group, keys, origins, prior, mask = map(int, line.split()[1:])
                cuts.append(dict(input=name, cut=cut, at=at, group=group, keys=keys,
                                 origins=origins, prior=prior, mask=mask))
        logs = [parse(p / f"{m}.{name}.events") for m in modes]
        rows = [compare(group) for group in zip(*(log[2] for log in logs), strict=True)]
        results.append(summarize(name, rows))
        if name == "focus":
            records, events, _ = logs[2]
            write(p / "bindings.csv", events)
            write(p / "records.csv", records)
            write(p / "visits.csv", rows)
        if name == "check":
            counts = Counter((r["plain"], r["gate"], r["extend"], r["added"] > 0,
                              r["witness"], r["confirmed"]) for r in rows)
            write(p / "transitions.csv", [
                dict(plain=a, gate=b, extend=c, added=int(d), witness=e, confirmed=f, count=n)
                for (a, b, c, d, e, f), n in sorted(counts.items())])
    write(p / "cases.csv", results)
    write(p / "cuts.csv", cuts)
    mismatches = []
    for line in (p / "verify.check.events").read_text().splitlines():
        if line.startswith("cut "):
            step, at, _, _, _, prior, mask = map(int, line.split()[1:])
        elif line.startswith("different "):
            assert prior == 1 and mask == 23 and at == -1
            prefix, saved, current = map(int, line.split()[1:])
            mismatches.append(dict(step=step, prefix=prefix, saved=saved, current=current))
    write(p / "origins.csv", mismatches)


def verify(p):
    masks = Counter((r["prior"], r["mask"]) for r in read(p / "cuts.csv") if r["input"] == "check")
    assert masks == {("0", "0"):55, ("1", "31"):331, ("1", "23"):10}
    assert len(read(p / "origins.csv")) == masks["1", "23"]
    records = read(p / "records.csv")
    # The group and other checks passed, but the final origin prefix did
    # not. Count saved answers on that side only, never claim replay hits.
    ends = Counter(int(r["step"]) for r in read(p / "origins.csv"))
    assert {max(int(r["step"]) for r in records if r["case"] == case)
            for case in {"0", "2"}} == set(ends)
    tails = []
    for case in ("0", "2"):
        group = [v for v in records if v["case"] == case]
        last = max(int(v["step"]) for v in group)
        tail = [v for v in group if int(v["step"]) == last]
        eligible = sum(int(v["eligible"]) for v in tail)
        tails.append(dict(recording=case, step=last, trials=ends[last], records=len(tail),
                          eligible=eligible, occurrences=ends[last]*len(tail),
                          eligible_occurrences=ends[last]*eligible))
    write(p / "tails.csv", tails)
    events = read(p / "bindings.csv")
    visits = read(p / "visits.csv")
    cases = read(p / "cases.csv")
    prior = Path(__file__).resolve().parent.parent / "2027-01-02-inference-retain"
    identity = ("case","step","visit","module","start","end")
    def key(v):
        return tuple(v[k] for k in identity)
    assessed = {key(v): v["choice"] for v in read(prior / "vertices.csv") if v["choice"] != "-1"}
    assert len(assessed) == len(visits)
    assert {key(v): v["plain"] for v in visits} == assessed
    assert sum(int(r["events"]) for r in records) == len(events)
    for r in records:
        assert r["eligible"] == str(int(not int(r["veto"]) and (
            r["before"] == r["limit"] or (int(r["clean"]) and int(r["valid"])))))
    assert [r["input"] for r in cases] == list(sets)
    assert {k: str(v) for k, v in summarize("focus", visits).items()} == cases[1]
    rows = read(p / "transitions.csv")
    total = [r for r in rows for _ in range(int(r["count"]))]
    row = summarize("check", total)
    assert all(str(v) == cases[0][k] for k, v in row.items() if k != "keys")
    assert (row["guards"], row["plain"]) == (3557, 3229)
    write(p / "focus.csv", [summarize(f"focus{i}", [v for v in visits if int(v["case"]) == i])
                            for i in (1, 3, 4, 5)])
    adds = []
    for r in records:
        refs = [e for e in events if all(r[k] == e[k] for k in ("case","step","visit","module"))]
        assert len(refs) == int(r["events"])
        if int(r["valid"]):
            assert [int(e["ordinal"]) for e in refs if int(e["fresh"])] == list(
                range(int(r["before"]), int(r["limit"])))
        if r["before"] != r["limit"] or int(r["veto"]):
            case = {"0":"1", "2":"5"}[r["case"]]
            seen = [v for v in visits if v["case"] == case and
                    all(v[k] == r[k] for k in ("step","visit","module","start","end"))]
            assert len(seen) <= 1
            adds.append(dict(**r, **{k: seen[0][k] if seen else -1
                                   for k in ("plain","extend","confirmed")}))
    write(p / "changes.csv", adds)


if __name__ == "__main__":
    p = Path(sys.argv[1])
    if (p / "plain.check.events").exists():
        extract(p)
    verify(p)
