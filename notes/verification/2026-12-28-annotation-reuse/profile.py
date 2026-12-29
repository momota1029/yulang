"""Collect Ir at entry edges, plus allocation counters, cache hits and output digests."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


def edges(path, long):
    # Match original symbols only. Recursive instances have a suffix such as '2.
    selected = {("Prelude>::compile_linked", "Prelude>::compile_body"): "compile"}
    if long:
        selected.update({
            ("Driver>::demand_columns", "lists::columns::annotation"): "columns",
            ("Driver>::demand_columns", "Driver>::checked_columns"): "check",
            ("Driver>::expect_in", "Modules>::types_at"): "scope",
            ("Driver>::expect_in", "Link>::structure_annotation"): "structure",
            ("Driver>::expect_in", "Driver>::expect_named"): "named",
        })
    raw = path.read_text()
    assert re.search(r"^events: Ir$", raw, re.M)
    symbols = dict(re.findall(r"^c?fn=\((\d+)\) (.+)", raw, re.M))
    counts = Counter()
    lines = iter(raw.splitlines())
    caller = callee = ""
    for line in lines:
        if line.startswith("fn=("):
            caller = symbols[line[4:].split(")")[0]]
        elif line.startswith("cfn=("):
            callee = symbols[line[5:].split(")")[0]]
        elif line.startswith("calls="):
            cost = int(next(lines).split()[1])
            for (src, dst), label in selected.items():
                if caller.endswith(src) and callee.endswith(dst):
                    counts[label + "_calls"] += int(line[6:].split()[0])
                    counts[label + "_ir"] += cost
    assert counts["compile_calls"] == 1
    assert all(counts[name + "_ir"] > 0 for name in selected.values()), counts
    return counts


def profile(root, task, version):
    out = root / f"{task}-{version}"
    keys, values = out.with_suffix(".alloc").read_text().splitlines()
    row = dict(task=task, version=version, **dict(zip(keys.split(), map(int, values.split()), strict=True)))
    document = task in ("paths", "graphics")
    row.update(edges(out.with_suffix(".cg"), document))
    if document:
        for ext in ("image", "pdf", "html"):
            data = out.with_suffix("." + ext).read_bytes()
            row[ext + "_sha256"] = sha256(data).hexdigest()
        if version == "scoped":
            events = Counter(out.with_suffix(".check-log").read_text().splitlines())
            for kind in ("column", "scalar", "structure"):
                row[kind + "_hits"] = events["CH " + kind]
                row[kind + "_stores"] = events["CM " + kind]
                assert row[kind + "_hits"] > 0
    return row


if __name__ == "__main__":
    for task in ("paths", "graphics", "single", "records", "calls", "unique", "nested", "nestedrows"):
        for version in ("base", "scoped"):
            print(json.dumps(profile(Path(sys.argv[1]), task, version)))
