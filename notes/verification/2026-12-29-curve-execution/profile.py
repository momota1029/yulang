"""Count VM work below the one run_session call, including its callees."""
import hashlib
import json
from pathlib import Path
import re
import sys


def calls(path):
    raw = path.read_text()
    assert re.search(r"^events: Ir$", raw, re.M)
    [total] = re.findall(r"^totals: (\d+)", raw, re.M)
    names = dict(re.findall(r"^c?fn=\((\d+)\) (.+)", raw, re.M))
    lines = iter(raw.splitlines())
    edges = []
    for line in lines:
        if line.startswith("fn=("):
            parent = names[line[4:].split(")")[0]]
        elif line.startswith("cfn=("):
            child = names[line[5:].split(")")[0]]
        elif line.startswith("calls="):
            count = int(line[6:].split()[0])
            cost = int(next(lines).split()[1])
            edges.append((parent, child, count, cost))
    run = "branch::Program>::run_session::<"
    [session] = [(n, ir) for _, dest, n, ir in edges if run in dest]
    assert session[0] == 1
    stats = dict(total_ir=int(total), run_ir=session[1])
    for key, dest in {
        "drop_slot": "drop_glue::<yu_core::recursive::branch::vm::Slot>",
        "borrowed": "branch::Op>::borrowed",
        "direct": "branch::vm::Machine>::direct",
    }.items():
        selected = [(n, ir) for src, target, n, ir in edges
                    if run in src and target.endswith(dest)]
        stats[key + "_calls"] = sum(n for n, _ in selected)
        stats[key + "_ir"] = sum(ir for _, ir in selected)
    return stats


def collect(root, version):
    for task in "polyline", "angles":
        [ready, counts] = (root / f"{task}.stats").read_text().splitlines()
        assert ready == "ready"
        allocs, reallocs, requested, peak = map(int, counts.split())
        data = (root / f"{task}.real").read_bytes()
        stats = {}
        if task == "polyline":
            assert data == (root / "polyline.txt").read_bytes()
            stats = calls(root / "polyline.cg")
        yield dict(task=task, version=version, allocs=allocs, reallocs=reallocs,
                   requested_bytes=requested, peak_growth=peak, size=len(data),
                   sha256=hashlib.sha256(data).hexdigest(), **stats)


if __name__ == "__main__":
    before, after = map(Path, sys.argv[1:])
    for pair in zip(collect(before, "before"), collect(after, "after"), strict=True):
        a, b = pair
        assert a["task"] == b["task"] and a["sha256"] == b["sha256"] and a["size"]
        for row in pair:
            print(json.dumps(row))
