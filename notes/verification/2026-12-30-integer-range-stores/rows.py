"""Isolate the first write and its consequences, including retained readers."""
import csv
import os
import random
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median

SIZE = 32768


def inputs(d):
    d.mkdir()
    for name in ("range", "middle", "packed", "wide", "prefix", "saved", "records"):
        span = f"(0..<{SIZE})"
        body = rf"{span}.map \i -> i"
        view = "xs"
        after = ""
        origin = 0
        seed = 13
        if name == "middle":
            body = rf"(0..<{SIZE + 2}).map \i -> i"
            view = "case xs:\n        [_,..ys,_] -> ys\n        _ -> []"
            origin = 1
        if name == "packed":
            body = rf"{span}.map \i -> builtin::int_mod i {SIZE}"
        if name == "wide":
            seed = 2**63
        total = SIZE-1 + origin
        result = "($row[0], $row[n-1], old[0], old[n-1])"
        expected = (seed, total, origin, total)
        if name in ("prefix", "saved"):
            after = "my copy = $row\n    " if name == "saved" else ""
            after += "for i in 1..<n:\n        &row[i] = $row[i-1] + $row[i]"
            expected = (seed, seed + SIZE*(SIZE-1)//2, origin, total)
            if name == "saved":
                result = "($row[0], $row[n-1], copy[0], copy[n-1])"
                expected = (seed, expected[1], seed, total)
        source = f"""my run n =
    my xs = {body}
    my $row = {view}
    my old = $row
    &row[0] = {seed}
    {after}
    {result}
say: run {SIZE}
"""
        if name == "records":
            source = rf"""struct item {{v: int}}
my run n =
    my $rows = (0..<n).map \i -> item {{v: i}}
    my old = $rows
    for i in 0..<n:
        &rows[i].v = i+1
    ($rows[0].v, $rows[n-1].v, old[0].v, old[n-1].v)
say: run {SIZE}
"""
            expected = (1, SIZE, 0, SIZE-1)
        (d/(name+".yu")).write_text(source)
        (d/(name+".out")).write_text(str(expected)+"\n")


def measure(d, engines):
    assert len(os.sched_getaffinity(0)) == 1
    jobs = sorted(d.glob("*.yu"))
    rng = random.Random(243)
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["case", "process", "engine", "trial", "ns", "local", "native", "range"])
    for i in range(8):
        rng.shuffle(jobs)
        for src in jobs:
            ref = src.with_suffix(".out").read_text().strip()
            for tag in (list(engines) if i%2 == 0 else reversed(engines)):
                text = subprocess.check_output(
                    [engines[tag]], cwd=d, input=src.stem+"\n"+"run\n"*6+"observe\nend\n",
                    env=dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off"), timeout=60, text=True)
                lines = text.splitlines()
                assert len(lines) == 10 and lines[1].startswith("case\tregisters\t"), lines[:2]
                counters = [int(re.search(r"\b"+k+r": (\d+)", lines[8])[1])
                            for k in ("local_steps", "local_native_steps", "range_elements")]
                for trial, line in enumerate(lines[2:8]):
                    ns, _, answer = line.split("\t")
                    assert ref == answer and int(ns) > 0, (src, tag, ref, answer)
                    out.writerow([src.stem, i, tag, trial, ns, *counters])
                sys.stdout.flush()


def report(path):
    data = defaultdict(lambda: defaultdict(list))
    counters = defaultdict(set)
    for r in csv.DictReader(path.open()):
        key = r["case"], r["engine"]
        if int(r["trial"]) >= 2:
            data[key][int(r["process"])].append(int(r["ns"])/1e6)
        counters[key].add((r["local"], r["native"], r["range"]))
    print("case engine median_ms min_ms max_ms local native range")
    for key, group in sorted(data.items()):
        assert len(group) == 8 and all(len(v)==4 for v in group.values())
        samples = list(map(median, group.values()))
        stats, = counters[key]
        print(*key, *(round(x, 6) for x in (median(samples), min(samples), max(samples))), *stats)


if __name__ == "__main__":
    d = Path(sys.argv[1]).absolute()
    if len(sys.argv) == 2:
        report(d)
    elif sys.argv[2] == "inputs":
        inputs(d)
    else:
        measure(d, {key:Path(path).absolute() for key,path in (arg.split("=",1) for arg in sys.argv[2:])})
