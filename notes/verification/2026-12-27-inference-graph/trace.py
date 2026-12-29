"""Prepare a temporary allocation probe or summarize one Callgrind and stack capture."""
import json
from pathlib import Path
import subprocess
import sys


def prepare(work):
    # Reuse the diagnostic's preallocated stack buffer. Keep the requested
    # size and up to nine caller addresses. Select functions after capture.
    src = Path("notes/verification/2026-12-27-small-allocations")
    sizes = (src / "sizes.rs").read_text()
    sizes = sizes.replace("size == 64", "size >= 256")
    sizes = sizes.replace("cursor::record();", "cursor::record(size);")
    (work / "sizes.rs").write_text(sizes)
    cursor = (src / "cursor.rs").read_text()
    start = cursor.index("    let mut args")
    stop = cursor.index("    // Load", start)
    cursor = cursor[:start] + "    let start: usize=1;\n    let size=usize::MAX-1;\n" + cursor[stop:]
    cursor = cursor.replace("pub fn record()", "pub fn record(size:usize)")
    cursor = cursor.replace("let mut row = [0; 10];", "let mut row = [0; 10]; row[0] = size;")
    cursor = cursor.replace("row.iter_mut().zip", "row.iter_mut().skip(1).zip")
    (work / "cursor.rs").write_text(cursor)


def summarize(work, version, task):
    symbols = {
        "build": "effects::graph::Graph>::build",
        "reach": "effects::graph::Graph>::reach",
        "resolve": "recursive::branch::shape::resolve_scoped",
        "body": "Prelude>::compile_body",
        "solve": "recursive::branch::compile::solve",
        "rows": "Driver>::solve_with",
    }
    prefix = work / f"{task}-{version}"
    lines = prefix.with_suffix(".full").read_text().splitlines()

    def count(pattern):
        values = [int(line.split()[0].replace(",", "")) for line in lines if pattern in line]
        if len(values) != 1:
            raise ValueError((pattern, values))
        return values[0]

    record = dict(task=task, version=version, total=count("PROGRAM TOTALS"))
    record.update({k: count(sym + " ") for k, sym in symbols.items()})
    nm = subprocess.check_output(["nm", "-SC", work / f"sizer-{version}"], text=True)
    for key in ("build", "resolve"):
        ranges = []
        for line in nm.splitlines():
            if line.endswith(symbols[key]):
                start, size = (int(x, 16) for x in line.split()[:2])
                ranges.append(range(start, start + size))
        if not ranges:
            raise ValueError(symbols[key])
        total = 0
        for line in prefix.with_suffix(".stacks").read_text().splitlines():
            if line.startswith("stack "):
                _, n, size, *pcs = line.split()
                if any(int(pc, 16) in region for region in ranges for pc in pcs):
                    total += int(n) * int(size, 16)
        record[key + "_bytes"] = total
    print(json.dumps(record))


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    if len(sys.argv) == 2:
        prepare(directory)
    else:
        summarize(directory, *sys.argv[2:])
