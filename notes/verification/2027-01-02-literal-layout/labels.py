"""File read, line trim, classification and sum. Run on a single CPU."""
from contextlib import ExitStack
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

LEVELS = "TRACE DEBUG INFO NOTICE WARNING ERROR CRITICAL UNKNOWN".split()
TOTAL = 1024 * sum(range(1, 8))


def python_run():
    total = 0
    with open("levels.txt", encoding="utf-8") as f:
        for line in f:
            s = line.rstrip()
            if s == "TRACE":
                total += 1
            elif s == "DEBUG":
                total += 2
            elif s == "INFO":
                total += 3
            elif s == "NOTICE":
                total += 4
            elif s == "WARNING":
                total += 5
            elif s == "ERROR":
                total += 6
            elif s == "CRITICAL":
                total += 7
    return total


if sys.argv[1] == "python":
    print("ready python", flush=True)
    for _ in sys.stdin:
        start = perf_counter_ns()
        value = python_run()
        print(perf_counter_ns() - start, value, flush=True)
    sys.exit(0)

node = r"""
const {readFileSync} = require('node:fs');
const input = require('node:readline').createInterface({input: process.stdin});
function score() {
    let n = 0;
    for (const line of readFileSync('levels.txt', 'utf8').split('\n')) {
        const s = line.trimEnd();
        if (s === 'TRACE') n += 1;
        else if (s === 'DEBUG') n += 2;
        else if (s === 'INFO') n += 3;
        else if (s === 'NOTICE') n += 4;
        else if (s === 'WARNING') n += 5;
        else if (s === 'ERROR') n += 6;
        else if (s === 'CRITICAL') n += 7;
    }
    return n;
}
console.log("ready node");
input.on("line", () => {
    const t = process.hrtime.bigint();
    const n = score();
    console.log((process.hrtime.bigint() - t).toString(), n);
});
"""

d = Path(sys.argv[1]).resolve()
here = Path(__file__).resolve().parent
cwd = d / "labels"
cwd.mkdir(exist_ok=True)
(cwd / "levels.txt").write_text(("\n".join(LEVELS) + "\n") * 1024)
(cwd / "labels.yu").write_bytes((here / "labels.yu").read_bytes())
os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
assert len(os.sched_getaffinity(0)) == 1
w = csv.writer(sys.stdout, lineterminator="\n")
w.writerow("trial version engine ns total".split())
yu = ["before", "after"]
args = {v: [d / ("worker-" + v), "labels.yu"] for v in yu}
args.update(python=[sys.executable, Path(__file__).resolve(), "python"], node=["node", "-e", node])
expected = f"{TOTAL}\n".encode()
data = json.dumps([list(expected), [], []], separators=(",", ":")).encode()
digest = sha256(len(data).to_bytes(8, 'little') + data).hexdigest()
with ExitStack() as stack:
    workers = {}
    for v, command in args.items():
        p = stack.enter_context(subprocess.Popen(command, cwd=cwd, text=True,
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE))
        ready, engine = p.stdout.readline().split()
        assert ready == "ready"
        workers[v] = (p, engine)
    for i in range(33):
        order = list(args)
        order = order[i % 4:] + order[:i % 4]
        if (i // 4) % 2:
            order.reverse()
        for v in order:
            p, engine = workers[v]
            print("1", file=p.stdin, flush=True)
            ns, answer = p.stdout.readline().split()
            assert answer == (digest if v in yu else str(TOTAL)), (v, answer, digest)
            w.writerow([i, v, engine, ns, TOTAL])
assert all(p.returncode == 0 for p, _ in workers.values())
