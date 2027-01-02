"""Collect actual restores and align each with its earlier hypothetical result."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
previous = here.parent / "2027-01-02-inference-origins"
sys.path.insert(0, str(here.parent / "2027-01-02-inference-signal"))
from stats import read, write
sys.path.insert(0, str(here.parent / "2027-01-02-inference-binders"))
import maps


suites = ("check", "focus", "alias", "report", "order", "edits")
modes = ("strict", "exact", "split", "verify", "inspect")


def parse(path):
    history, full, tails, visits, audit = [], [], [], [], []
    mismatch = False
    counts = Counter()
    footprint = None
    domain = None
    pending = None
    span = None
    case = -1
    for line in path.read_text().splitlines():
        if line.startswith("detail\t"):
            _,kind,left,right = line.split("\t")
            assert left != right
            counts[kind] += 1
            if maps.order.ordered(left) != maps.order.ordered(right):
                counts["remaining"] += 1
            continue
        op, *a = line.split()
        if op == "case":
            case = int(a[-1])
        if op == "domain":
            domain = tuple(map(int, a))
        if op == "cut":
            step, at, group, refs, origins, prior, mask = map(int, a)
            mismatch = at == -1 and mask == 23
        if op in ("cut", "guard", "case", "done", "skip"):
            if op != "guard" or not mismatch:
                history.append(line)
            full.append(line)
        if op == "guard" and mismatch:
            assert span is None
            span = a
        if op == "terminal":
            number, old, accepted, partial = map(int, a)
            assert number == step and old == prior and accepted == (mask == 31)
            assert not partial or mismatch
            assert domain is None or (domain[0] == step and domain[3] == origins)
            tails.append(dict(run=len(tails),case=case,step=step,mask=mask,origins=origins,
                              weak=domain[2] if domain else -1,domain=domain[1] if domain else -1,
                              partial=partial))
            domain = None
        elif op == "trial":
            number, visit, reason, eligible = map(int,a)
            assert number == step and mismatch and tails[-1]["partial"]
            if reason == 8:
                assert span is None
                module, start, end = "-", -1, -1
            else:
                choice, _, module, start, end, _ = span
                assert int(choice) == reason
                span = None
            visits.append(dict(run=len(tails)-1,step=step,visit=visit,module=module,start=start,end=end,reason=reason,
                               eligible=eligible,restored=0))
        elif op == "restored":
            r = visits[-1]
            assert (r["step"],r["visit"]) == tuple(map(int,a)) and r["reason"] == 0
            assert r["eligible"] and not r["restored"]
            r["restored"] = 1
        elif op == "footprint":
            assert footprint is None
            footprint = tuple(map(int,a))
        elif op == "checked":
            assert pending is None
            pending = tuple(map(int,a))
        elif op == "compare" and pending is not None:
            number, visit, eligible, state = pending
            assert footprint[:2] == (number,visit)
            _,_,same,names,miss,paths = footprint
            caps, mask_eq, covered, assigned, ok = map(int,a)
            assert (mask_eq != 127) == bool(counts)
            assert not counts["other"]
            assert bool(counts["input"]) == (not mask_eq & 2)
            assert bool(counts["output"]) == (not mask_eq & 16)
            assert bool(counts["local"]+counts["arguments"]) == (not mask_eq & 32)
            audit.append(dict(run=len(tails)-1,step=number,visit=visit,eligible=eligible,
                              state=state,mask=mask_eq,covered=covered,again=ok,
                              same=same,names=names,miss=miss,paths=paths,
                              inputs=counts["input"],outputs=counts["output"],locals=counts["local"],
                              arguments=counts["arguments"],remaining=counts["remaining"]))
            footprint = None
            counts.clear()
            pending = None
    assert pending is None and footprint is None and span is None and not counts
    return history, full, tails, visits, audit


def digest(lines):
    return sha256("".join(line+"\n" for line in lines).encode()).hexdigest()


def collect(p):
    cases, cuts, checks, actual = [], [], [], []
    hashes = {}
    for suite in suites:
        base = (p/f"base.{suite}").read_bytes()
        checks.append(f"{sha256(base).hexdigest()}  base.{suite}")
        for m in modes:
            if m=="inspect" and suite!="check":
                continue
            assert (p/f"{m}.{suite}").read_bytes() == base
            history, full, tails, visits, audit = parse(p/f"{m}.{suite}.events")
            if m == "strict":
                original = history
            assert history == original, (suite,m)
            if suite == "check":
                assert Counter(line.split()[1] for line in history if line.startswith("guard ")) == {"0":3557}
                assert Counter(line.split()[-1] for line in history if line.startswith("cut ")) == {
                    "0":55, "31":331, "23":10}
            if m == "split":
                fast = full
            if m == "verify":
                assert fast == full
            if m == "inspect":
                write(p/"audit.csv",audit)
            if suite == "check" and m in ("split","exact"):
                actual.extend(dict(mode=m,**r) for r in visits)
            if suite in ("check","alias"):
                cuts.extend(dict(suite=suite,mode=m,**r) for r in tails)
            hashes[m,suite] = digest(full)
            checks.append(f"{hashes[m,suite]}  {m}.{suite}.decisions")
            assert all(r["restored"] == (m!="inspect" and r["reason"]==0) for r in visits)
            cases.append(dict(suite=suite,mode=m,decisions=sum(x.startswith("guard ") for x in history),
                              terminals=len(tails),partial=sum(r["partial"] for r in tails),
                              eligible=sum(r["eligible"] for r in visits),
                              restored=sum(r["restored"] for r in visits)))
    for line in (previous/"checks.txt").read_text().splitlines():
        h, name = line.split()
        if name.startswith("base.") and name.split(".")[1] in suites:
            assert (h+"  "+name) in checks
        if name.startswith("extend.") and name.split(".")[1] in suites:
            assert hashes["strict",name.split(".")[1]] == h
    write(p/"visits.csv",actual)
    write(p/"cuts.csv",cuts)
    write(p/"cases.csv",cases)
    (p/"checks.txt").write_text("\n".join(checks)+"\n")



def key(r):
    return tuple(int(r[k]) for k in ("run","step","visit"))


def summarize(p):
    maps.self_test()
    cases = read(p/"cases.csv")
    rows = read(p/"visits.csv")
    audit = read(p/"audit.csv")
    cuts = read(p/"cuts.csv")
    assert [(r["suite"],r["mode"]) for r in cases] == [
        (s,m) for s in suites for m in modes if s=="check" or m!="inspect"]
    for m in modes:
        ts = [r for r in cuts if r["suite"]=="check" and r["mode"]==m]
        assert [int(r["run"]) for r in ts] == list(range(12))
        assert [int(r["mask"]) for r in ts] == [0 if i in (0,4) else 23 for i in range(12)]
        expected = {"strict": [], "exact": [1,5,6,7,10,11]}.get(m, [1,2,3,5,6,7,8,9,10,11])
        assert [int(r["run"]) for r in ts if r["partial"]=="1"] == expected
        if m in ("exact","split"):
            assert {int(r["run"]) for r in rows if r["mode"]==m} == set(expected)
        if m=="inspect":
            continue
        aliases = [r for r in cuts if r["suite"]=="alias" and r["mode"]==m]
        assert [int(r["case"]) for r in aliases] == [*range(10),12]
        assert [int(r["case"]) for r in aliases if r["partial"]=="1"] == (
            [1,2] if m in ("split","verify") else [])
        if m!="strict":
            assert [int(r["domain"]) for r in aliases[5:10]] == [2,2,2,3,3]
    checked = {key(r): r for r in audit}
    assert len(audit) == len(checked) == 505
    previous_runs = {r["run"]:r for r in read(previous/"runs.csv")}
    shadow = {(int(r["run"]),int(previous_runs[r["run"]]["step"]),int(r["visit"])):r
              for r in read(previous/"fold-visits.csv") if previous_runs[r["run"]]["prior"]=="1"}
    assert len(shadow) == sum(int(r["visits"]) for r in previous_runs.values() if r["prior"]=="1")
    for r in cuts:
        if r["suite"]=="check":
            old = previous_runs[r["run"]]
            assert r["step"] == old["step"] and r["mask"] == old["mask"]
    assert set(checked) == {k for k,r in shadow.items() if r["eligible"]!="-1"}
    assert {key(r) for r in rows if r["mode"]=="split"} == set(shadow)
    for r in rows:
        old = shadow[key(r)]
        if old["eligible"] == "-1":
            assert r["reason"] == "8" and r["module"] == "-"
        else:
            assert all(r[k] == old[k] for k in ("module","start","end","eligible"))
    for r in audit:
        assert r["eligible"] == shadow[key(r)]["eligible"]
        assert r["state"] == r["covered"] == "1" and r["again"] == r["eligible"]
        assert r["same"] == "1" and r["remaining"] == "0"
    out = []
    for mode in ("exact", "split"):
        batch = [r for r in rows if r["mode"]==mode]
        assert len(batch)==len({key(r) for r in batch})
        benchmark = next(r for r in cases if r["suite"]=="check" and r["mode"]==mode)
        assert sum(int(r["restored"]) for r in batch)==int(benchmark["restored"])
        for i in range(12):
            trials = [r for r in batch if int(r["run"]) == i]
            if not trials:
                continue
            assert len(trials)==int(previous_runs[str(i)]["visits"])
            restores = [key(r) for r in trials if r["restored"]=="1"]
            expected = [k for k,r in shadow.items() if k[0]==i and r["eligible"]=="1" and
                        r["unknown"]=="0" and r["residual"]=="0" and int(r["failures"]) & 15 == 0
                        and r["calls"]=="1"]
            assert set(restores) == set(expected) and set(restores) <= set(checked)
            witnesses = [checked[k] for k in restores]
            out.append(dict(mode=mode,run=i,step=trials[0]["step"],visits=len(trials),
                            eligible=sum(int(r["eligible"]) for r in trials),predicted=len(expected),
                            restored=len(restores),direct=sum(shadow[k]["internal"]=="0" for k in restores),
                            different=sum(w["mask"]!="127" for w in witnesses),
                            **{j:sum(int(w[j]) for w in witnesses) for j in
                               ("names","miss","paths","inputs","outputs","locals","arguments","remaining")}))
    write(p/"results.csv",out)


if __name__ == "__main__":
    p = Path(sys.argv[1])
    if (p/"split.check.events").exists():
        collect(p)
    summarize(p)
