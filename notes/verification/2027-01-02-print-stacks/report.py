import json
import os
import subprocess
from bisect import bisect_right
from pathlib import Path
import re
from collections import Counter, defaultdict
import csv
import sys


def source(name):
    name = os.path.normpath(name)
    if "/notes/" in name:
        name = "notes/" + name.split("/notes/")[-1]
    if "/crates/" in name:
        name = "crates/" + name.split("/crates/")[-1]
    return name.replace("crates/yu-core/src/effect/nominal/syntax/script/", "script/").replace(
        "crates/yu-core/src/recursive/branch/", "branch/").replace(
        "crates/yu-core/src/", "core/").replace("crates/yu-core/examples/math_pdf/", "pdf/")


def clean(name):
    return re.sub(r"::h[a-f0-9]{16}$", "", name).replace(
        "yu_core::effect::nominal::syntax::script::", "script::").replace(
        "yu_core::recursive::branch::", "branch::").replace(
        "yu_core::effect::nominal::syntax::", "syntax::")


def physical(binary, table):
    # Keep one real symbol per PC. The first DWARF name may be an
    # inlined Vec::get, while its last entry may have lost the prefix.
    text = subprocess.check_output(["nm", "-SnC", "--defined-only", binary], text=True)
    starts, entries = [], []
    for line in text.splitlines():
        fields = line.split(maxsplit=3)
        if len(fields) < 4 or fields[2] not in ("T", "t", "w", "W"):
            continue
        begin, size = [int(x, 16) for x in fields[:2]]
        if size:
            starts.append(begin)
            entries.append((begin+size, clean(fields[-1])))
    assert starts and starts == sorted(starts)
    result = {}
    for key, frames in table.items():
        pc = int(key)
        i = bisect_right(starts, pc)-1
        name = entries[i][1] if i >= 0 and pc < entries[i][0] else clean(frames[0][0])
        result[pc] = name, tuple(source(site) for _, site in frames)
    return result


def samples(root):
    for name in ("yuami", "worker"):
        groups, table = json.loads((root/f"{name}.json").read_text())
        entries = physical(root/name, table)
        for key, group in sorted(groups.items()):
            case, mode, *run = key.split("-")
            for chain in group:
                yield case, mode, (run or ["1"])[0], [
                    entries[pc] if isinstance(pc, int) else (pc, (pc,)) for pc in chain
                ]


PHASES = ("inference", "expansion", "archive", "compile-other", "restore", "writer", "pdf", "other")


def at(frame, file):
    for loc in reversed(frame[1]):
        path, _, line = loc.rpartition(":")
        if path == file and line.isdecimal():
            return int(line)
    return 0


def phase(stack):
    flags = set()
    names = {
        "<script::Driver>::infer_linked_rows": "inference",
        "<script::Driver>::expand_call": "expansion",
        "<script::cache::print::Capture>::record": "archive",
        "<syntax::prelude::Prelude>::compile_body": "compile-other",
        "<script::cache::Request>::load_print": "restore",
    }
    for frame in stack:
        if frame[0] in names:
            flags.add(names[frame[0]])
        elif frame[0] == "yuami::invoke::{closure#16}":
            line = at(frame, "core/bin/yuami.rs")
            if line == 608:
                flags.add("writer")
            if line == 615:
                flags.add("pdf")
    return flags


def decode_site(stack):
    for frame in stack:
        if frame[0] == "script::cache::print::decode":
            return {147: "inflate", 149: "instructions", 150: "program",
                    152: "validate", 155: "prepare"}.get(at(frame, "script/cache/print.rs"), "other")
    return "other"


def vm_site(stack):
    for frame in stack:
        line = at(frame, "branch/vm.rs")
        if 524 <= line <= 799:
            for low, high, name in [
                (554, 554, "registers"), (579, 579, "finish"),
                (587, 589, "assign"), (590, 610, "binary"),
                (637, 649, "handler"), (650, 662, "primitive"),
                (663, 678, "list"), (679, 704, "match"),
                (705, 707, "select"), (708, 749, "eval"), (750, 761, "set")
            ]:
                if low <= line <= high:
                    return name
            return "dispatch-and-other"
    return "unassigned"


def report(root, out):
    tables = defaultdict(Counter)
    runs = defaultdict(Counter)
    tops = defaultdict(Counter)
    for case, mode, trial, stack in samples(root):
        obs = runs[case, mode, trial]
        obs["total"] += 1
        obs["max_depth"] += len(stack) == 127
        obs["unknown"] += stack[0][0] in {"unknown", "??"}
        top = stack[0][0].split("::<", 1)[0]
        tops[case, mode, "symbol"][top[:110]] += 1
        tops[case, mode, "source"][stack[0][1][0]] += 1
        if mode == "writer":
            site = vm_site(stack)
            tables[case, "vm"][site] += 1
            if top == "branch::vm::select::literal":
                tables[case, "literal"][site] += 1
        else:
            flags = phase(stack)
            chosen = next((tag for tag in PHASES if tag in flags), "other")
            obs[chosen] += 1
            obs["overlap"] += int(len(flags - {"compile-other"}) > 1)
            tables[case, mode][chosen] += 1
            if chosen == "restore":
                tables[case, "restore"][decode_site(stack)] += 1
            if chosen == "inference":
                for frame in stack:
                    if frame[0] == "<syntax::prelude::Prelude>::compile_body":
                        line = at(frame, "core/effect/nominal/syntax/script.rs")
                        tables[case, "inference"][str(line)] += 1
                        break
                else:
                    tables[case, "inference"]["unknown"] += 1
    with (out/"samples.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        cols = ["total", "max_depth", "unknown", "overlap", *PHASES]
        w.writerow(["case", "mode", "run", *cols])
        for key, obs in sorted(runs.items()):
            w.writerow([*key, *[obs[col] for col in cols]])
    with (out/"groups.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["case", "group", "part", "samples", "total", "percent"])
        for (case, group), counts in sorted(tables.items()):
            for part, n in counts.most_common():
                w.writerow([case, group, part, n, counts.total(), round(n*100/counts.total(), 3)])
    with (out/"self.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["case", "mode", "view", "samples", "percent", "location"])
        for key, counts in sorted(tops.items()):
            for frame, n in counts.most_common(25):
                w.writerow([*key, n, round(n*100/counts.total(), 3), frame])
    return tables


if __name__ == "__main__":
    report(*map(Path, sys.argv[1:]))
