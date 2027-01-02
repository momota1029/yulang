"""Read a table or build tiered charges. Process startup and compilation are excluded."""
from contextlib import ExitStack
import csv
from hashlib import sha256
from itertools import accumulate
import json
import os
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns


def tiers():
    table, total = [], 0
    for units in range(4096):
        if units < 128:
            cents = 3 * units
        elif units < 512:
            cents = 384 + (units - 128) * 5
        elif units < 2048:
            cents = 2304 + (units - 512) * 7
        else:
            cents = 13056 + (units - 2048) * 9
        table.append([1.0 * cents])
        total += cents
    return total, table[4095][0]


def rows():
    table = []
    for i in range(4096):
        x = i * 0.25 - 500.0
        table.append([x, x*x + 1.0])
    count, area = 0, 0.0
    for i in range(4096):
        row = table[i]
        category = "left" if row[0] < 0.0 else "right"
        if category == "right" and row[1] > 100.0:
            count += 1
            area += row[1]
    return count, area


if sys.argv[1] == "python":
    run = {"tiers": tiers, "rows": rows}[sys.argv[2]]
    print("ready python", flush=True)
    for _ in sys.stdin:
        start = perf_counter_ns()
        result = run()
        print(perf_counter_ns()-start, json.dumps(result), flush=True)
    sys.exit(0)

node = r"""
const input = require('node:readline').createInterface({input: process.stdin});
function tiers() {
    const table = [];
    let total = 0;
    for (let units=0; units<4096; ++units) {
        let cents;
        if (units < 128) cents = 3 * units;
        else if (units < 512) cents = 384 + (units - 128) * 5;
        else if (units < 2048) cents = 2304 + (units - 512) * 7;
        else cents = 13056 + (units - 2048) * 9;
        table.push([1.0 * cents]);
        total += cents;
    }
    return [total,table[4095][0]];
}
function rows() {
    const table = [];
    for (let i=0; i<4096; ++i) {
        const x = i * 0.25 - 500.0;
        table.push([x,x*x + 1.0]);
    }
    let count = 0, area = 0.0;
    for (let i=0; i<4096; ++i) {
        const row = table[i];
        const category = row[0] < 0.0 ? "left" : "right";
        if (category === "right" && row[1] > 100.0) {
            ++count;
            area += row[1];
        }
    }
    return [count,area];
}
const run = {tiers, rows}[process.argv[1]];
console.log("ready node");
input.on("line", () => {
    const t = process.hrtime.bigint();
    const result = run();
    console.log((process.hrtime.bigint() - t).toString(), JSON.stringify(result));
});
"""

d = Path(sys.argv[1]).resolve()
here = Path(__file__).resolve().parent
os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
assert len(os.sched_getaffinity(0)) == 1
w = csv.writer(sys.stdout, lineterminator="\n")
w.writerow("case trial version engine ns".split())
charges = list(accumulate([0] + [3]*128 + [5]*384 + [7]*1536 + [9]*2047))
expected = {"tiers": (sum(charges), float(charges[-1])), "rows": (2056, 191700604.75)}
yu = ["before", "after"]
for case, source in [("tiers", here / "tiers.yu"),
                     ("rows", here.parent / "2027-01-01-vm-literals/rows.yu")]:
    answer = expected[case]
    # Script returns one unit root per top-level expression (loops, close, say).
    roots = ["()"] * {"tiers": 3, "rows": 4}[case]
    data = json.dumps([list(f"{answer}\n".encode()), roots, []], separators=(",", ":")).encode()
    digest = sha256(len(data).to_bytes(8, 'little') + data).hexdigest()
    for v in yu:
        assert (d / f"access-{v}/{case}.out").read_text() == f"{answer}\n"
    commands = {v: [d / ("worker-" + v), source] for v in yu}
    commands.update(python=[sys.executable, Path(__file__).resolve(), "python", case],
                    node=["node", "-e", node, case])
    for reverse in (False, True):
        with ExitStack() as stack:
            workers = {}
            keys = list(commands)[::-1 if reverse else 1]
            for v in keys:
                p = stack.enter_context(subprocess.Popen(commands[v], text=True,
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE))
                ready, engine = p.stdout.readline().split()
                assert ready == "ready" and (v not in yu or engine == "script")
                workers[v] = (p, engine)
            for trial in range(65):
                order = keys[trial % 4:] + keys[:trial % 4]
                if (trial // 4) % 2:
                    order.reverse()
                for v in order:
                    p, engine = workers[v]
                    print("1", file=p.stdin, flush=True)
                    ns, result = p.stdout.readline().strip().split(" ", 1)
                    if v in yu:
                        assert result == digest, (case, v, result, digest)
                    else:
                        assert json.loads(result) == list(answer)
                    w.writerow([case, trial + 65*reverse, v, engine, ns])
        assert all(p.returncode == 0 for p, _ in workers.values())
