"""Isolate queue, bounds checks and tuple iteration, with independent answers."""
import csv
import os
import random
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median


def reference(w, threshold):
    dist = [-1] * (w*w)
    dist[0] = 0
    queue = [0]
    for c in queue:
        for dx, dy in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
            x, y = c % w + dx, c // w + dy
            if 0 <= x < w and 0 <= y < w:
                t = y*w + x
                if dist[t] == -1 and t*7919 % 10 >= threshold:
                    dist[t] = dist[c] + 1
                    queue.append(t)
    return sum(dist[t] for t in queue)


def generate(d, src):
    d.mkdir(exist_ok=True)
    def put(k, text, expected):
        (d/(k+".yu")).write_text(text.rstrip()+"\n")
        (d/(k+".out")).write_text(str(expected)+"\n")
    text = src.read_text().split("my a0_ =")[0]+"say: f()\n"
    moves = "[(1,0),(0-1,0),(0,1),(0,0-1)]"
    assert text.count(moves) == 1
    put("bfs", text, reference(80, 3))
    bound = text.replace(moves, "moves").replace("my f () =", "my moves = "+moves+"\nmy f () =")
    put("bound", bound, reference(80, 3))
    put("open", text.replace("10 < 3", "10 < 0"), reference(80, 0))
    put("offset", text.replace("w = 80", "w = 83"), reference(83, 3))
    put("inline", text.replace("not wall t", "not (std::int::mod (t*7919) 10 < 3 and t > 0)"),
        reference(80, 3))
    put("negative", text.replace("0-1", "-1"), reference(80, 3))
    put("queue", """my run n =
    my $queue = [0]
    my $s = 0
    for i in 0..<n:
        my t = $queue[i]+1
        &queue += [t]
        &s += t
    $s
say: run 2048""", sum(range(1, 2049)))
    rows = """my run n =
    my $s = 0
    for i in 0..<n:
        for (x,y) in [(1,2),(3,4),(5,6),(7,8)]:
            if x < 6 and i > y: &s += x*i+y
    $s
say: run 2048"""
    expected = sum(x*i+y for i in range(2048) for x,y in [(1,2),(3,4),(5,6)] if i > y)
    put("pairs", rows, expected)
    put("variable", rows.replace("my run n =", "my run n =\n    my a = n-2047")
        .replace("[(1,2)", "[(a,2)"), expected)


def run(d, engines):
    assert len(os.sched_getaffinity(0)) == 1
    rng = random.Random(244)
    cases = sorted(d.glob("*.yu"))
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow("case process engine trial ns instructions windows local calls reused copied answer".split())
    for i in range(8):
        rng.shuffle(cases)
        for src in cases:
            answer = src.with_suffix(".out").read_text().strip()
            for tag in (list(engines) if i%2 == 0 else reversed(engines)):
                result = subprocess.check_output([engines[tag]], cwd=d,
                    input=src.stem+"\n"+"run\n"*6+"observe\nend\n", text=True, timeout=90,
                    env=dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off"))
                lines = result.splitlines()
                assert len(lines) == 10 and lines[1].startswith("case\tregisters\t"), lines[:2]
                stats = [int(lines[1].split("\t")[2])]
                for k in ("tuple_windows", "local_steps", "calls", "reused_lists", "copied_items"):
                    stats.append(int(re.search(r"\b"+k+r": (\d+)", lines[8])[1]))
                for trial, line in enumerate(lines[2:8]):
                    ns, _, value = line.split("\t")
                    assert value == answer and int(ns) > 0, (src, value, answer)
                    out.writerow([src.stem, i, tag, trial, ns, *stats, answer])
                sys.stdout.flush()


def report(f):
    data = defaultdict(lambda: defaultdict(list))
    stats = defaultdict(set)
    for row in csv.DictReader(f.open()):
        key = row["case"], row["engine"]
        if int(row["trial"]) >= 2:
            data[key][int(row["process"])].append(int(row["ns"])/1e6)
        stats[key].add(tuple(row[k] for k in "instructions windows local calls reused copied answer".split()))
    print("case engine median_ms min_ms max_ms instructions windows local calls reused copied answer")
    for key, group in sorted(data.items()):
        assert len(group) == 8 and all(len(x) == 4 for x in group.values())
        samples = list(map(median, group.values()))
        counters, = stats[key]
        print(*key, *(round(x, 6) for x in (median(samples), min(samples), max(samples))), *counters)


if __name__ == "__main__":
    path = Path(sys.argv[1]).resolve()
    if len(sys.argv) == 2:
        report(path)
    elif sys.argv[2] == "inputs":
        generate(path, Path(sys.argv[3]))
    else:
        run(path, {k: Path(v).resolve() for k,v in (a.split("=",1) for a in sys.argv[2:])})
