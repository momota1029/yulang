"""C778 固定パネルの集計。goal/ から実行し、全区間の完走とキーを照合する。"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from itertools import product
import subprocess
import sys
import time

TOTAL = "total" in sys.argv[2:]


def batch(start, end):
    result = subprocess.run(
        [".lake/build/dotprobe/probe", "../notes/handoff/i150-corpus/inputs.json",
         str(start), str(end)] + (["total"] if TOTAL else []), text=True, stdout=subprocess.PIPE, check=True)
    lines = result.stdout.splitlines()
    assert lines.pop() == f"DONE,{start},{end}"
    return lines


def summarize(lines):
    keys = [(m, i, j, k) for m, ni, nj, nk in
            [(0, 7, 8, 5), (1, 7, 9, 26), (2, 6, 6, 25)]
            for i, j, k in product(range(ni), range(nj), range(nk))]
    if TOTAL:
        return summarize_total(keys, lines)
    inputs, data, fixes, examples = {}, {}, {}, {}
    for line in lines:
        kind, idx, m, i, j, k, rest = line.split(",", 6)
        idx = int(idx)
        assert tuple(map(int, (m, i, j, k))) == keys[idx]
        if kind == "INPUT":
            assert idx not in inputs
            inputs[idx] = rest.split(",")
        else:
            tag, fields = rest.split(",", 1)
            key = idx, tag
            if kind == "ROW":
                examples.setdefault(key, []).append(line)
            else:
                tab = {"DATA": data, "FIX": fixes}[kind]
                assert key not in tab
                tab[key] = fields.split(",")
    assert sorted(inputs) == list(range(len(keys)))
    routes = Counter()
    totals, details, repaired, seen = Counter(), Counter(), Counter(), Counter()
    for idx, (m, i, j, k) in enumerate(keys):
        ok, route = inputs[idx]
        routes[m, route] += 1
        assert (ok == "true") == (route in ("same", "different", "onlyReturn"))
        pre = (idx, "pre")
        ret = (idx, "returned") if route != "same" else pre
        assert (pre in data) == (route in ("same", "different", "onlyPre"))
        assert ((idx, "returned") in data) == (route in ("different", "onlyReturn"))
        for name, key in [("pre", pre), ("return", ret if ok == "true" else None),
                          ("replay", ret if ok == "true" else pre)]:
            if key not in data:
                totals[name, m, ok, "-", "-"] += 1
                continue
            actual, shape, ans, slots, bounds = data[key]
            assert actual == ok and ans in ("true", "false")
            assert (key in fixes) == (shape == "false")
            totals[name, m, ok, shape, ans] += 1
            if shape == "false" or ok != ans:
                variant = (name, k % 13, ok, shape, ans)
                details[variant] += 1
                if seen[variant] < 1 and (name == "pre" or key != pre):
                    print(*examples[key], sep="\n")
                seen[variant] += 1
            if key in fixes:
                method, valid, norm = fixes[key]
                repaired[name, method, valid, ok, norm] += 1
    for label, counts in [("routes", routes), ("totals", totals),
                          ("exceptions", details), ("repair", repaired)]:
        print(label)
        for key, count in sorted(counts.items()):
            print(*key, count)


def summarize_total(keys, lines):
    inputs, results = {}, {}
    counts, timings, routes = Counter(), [], Counter()
    for line in lines:
        kind, idx, m, i, j, k, *rest = line.split(",")
        idx = int(idx)
        assert tuple(map(int, (m, i, j, k))) == keys[idx]
        if kind == "INPUT":
            assert idx not in inputs
            inputs[idx] = rest
        else:
            tag, public, eligible, old, shape, ans, ns = rest
            assert kind == "TOTAL" and (idx, tag) not in results
            assert eligible == shape == "true", line
            assert ans in ("true", "false")
            results[idx, tag] = public, old, ans
            timings.append(int(ns))
    assert sorted(inputs) == list(range(len(keys)))
    for idx, (m, *_) in enumerate(keys):
        ok, route = inputs[idx]
        routes[m, route] += 1
        assert (ok == "true") == (route in ("same", "different", "onlyReturn"))
        pre = idx, "pre"
        ret = pre if route == "same" else (idx, "returned")
        assert (pre in results) == (route in ("same", "different", "onlyPre"))
        assert ((idx, "returned") in results) == (route in ("different", "onlyReturn"))
        for name, key in [("pre", pre), ("return", ret if ok == "true" else None),
                          ("replay", ret if ok == "true" else pre)]:
            if key not in results:
                counts[name, m, ok, "-", "-"] += 1
                continue
            public, old, ans = results[key]
            assert public == ok
            counts[name, m, ok, old, ans] += 1
            if ans != ok:
                print("disagree", name, idx)
    print("routes", sorted(routes.items()))
    for key, count in sorted(counts.items()):
        print(*key, count)
    print("calls", len(timings), "sum_ns", sum(timings), "max_ns", max(timings))


if __name__ == "__main__":
    start_time = time.monotonic()
    lines = []
    with ThreadPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv) > 1 else 10) as pool:
        jobs = [pool.submit(batch, start, min(2818, start + 26))
                for start in range(0, 2818, 26)]
        for n, job in enumerate(as_completed(jobs), 1):
            lines.extend(job.result())
            if n % 10 == 0 or n == len(jobs):
                print(f"{n}/{len(jobs)}", file=sys.stderr, flush=True)
    summarize(lines)
    print("elapsed_s", time.monotonic() - start_time)
