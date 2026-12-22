"""Reproduce the statistics dispatch inputs and paired CLI measurements from the repository root."""

import argparse
import re
import statistics
import subprocess
import sys
import time
from pathlib import Path


def collect(directory):
    # This snapshot uses the order and batch size of the December 22 checks.
    sys.path.insert(0, str(Path("tools/stats").resolve()))
    from check_methods import METHODS, cases

    directory.mkdir()
    for name in ("small", "guide", "batches"):
        (directory / name).mkdir()

    def write(name, i, text, width=3):
        (directory / name / f"{i:0{width}d}.yu").write_text(text, encoding="utf-8")

    write("small", 0, "say: 2.0 + 2.0\n", 2)
    write("small", 2, "use std::stats::*\nsay: mean [2,3,4]\n", 2)
    write("small", 4, "use std::stats::*\nsay: [2,3,4] | describe\n", 2)
    write("small", 5, "use std::stats::methods::*\nsay: [2,3,4].mean\n", 2)

    docs = sorted(Path("examples/stats").glob("*.md"))
    guide = "\n".join(p.read_text(encoding="utf-8") for p in docs)
    snippets = re.findall(r"```yulang\n(.*?)```", guide, re.DOTALL)
    for i, source in enumerate(snippets, 1):
        write("guide", i, source)

    # Keep the all-at-once public binding probe separate from the examples.
    root = Path("lib/std/stats.yu")
    names = [
        name
        for path in [root, *sorted(root.with_suffix("").glob("*.yu"))]
        for name in re.findall(
            r"^pub (?!use |role |struct )(\w+)", path.read_text(encoding="utf-8"), re.MULTILINE
        )
    ]
    modules = dict.fromkeys(re.findall(r"^#{2,3} .*?(std::stats(?:::\w+)*)", guide, re.MULTILINE))
    program = "".join(f"use {name}::*\n" for name in modules)
    program += "".join(f"my exported_{name} = {name}\n" for name in names)
    program += "say: exported_mean [2,3,4]\nsay: exported_median [1,2,7]\n"
    (directory / "exports.yu").write_text(program, encoding="utf-8")

    uses = re.findall(r"^use .*\n", METHODS.read_text(encoding="utf-8"), re.MULTILINE)
    imports = "".join(uses) + "use std::stats::methods::*\n"
    batch = 0
    for setup, checks in cases():
        for start in range(0, len(checks), 24):
            batch += 1
            body = "".join(
                f"say: {method}\nsay: {function}\n"
                for _, method, function in checks[start : start + 24]
            )
            write("batches", batch, imports + setup + body)
    print(f"{len(snippets)} guide examples, {batch} method batches")


def run(exe, source):
    start = time.perf_counter_ns()
    result = subprocess.run([exe, "run", source], capture_output=True, timeout=15, check=True)
    ms = (time.perf_counter_ns() - start) / 1e6
    return (result.stdout, result.stderr), ms


def cold(old, new, files):
    if old.resolve() == new.resolve():
        raise ValueError("two distinct CLI binaries required")
    for source in files:
        expected, _ = run(old, source)
        if run(new, source)[0] != expected:
            raise AssertionError(source)
        pairs = {old: [], new: []}
        for i in range(3):
            for exe in ((old, new) if i % 2 == 0 else (new, old)):
                value, ms = run(exe, source)
                if value != expected:
                    raise AssertionError((exe, source))
                pairs[exe].append(ms)
        print(source, source.stat().st_size, end=" ")
        for xs in pairs.values():
            print(f"{statistics.median(xs):.3f}[{min(xs):.3f},{max(xs):.3f}]", end=" ")
        print(f"{statistics.median(pairs[old]) / statistics.median(pairs[new]):.3f}x", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    modes.add_parser("collect").add_argument("directory", type=Path)
    bench = modes.add_parser("cold")
    bench.add_argument("old", type=Path)
    bench.add_argument("new", type=Path)
    bench.add_argument("files", type=Path, nargs="+")
    args = parser.parse_args()
    if args.mode == "collect":
        collect(args.directory)
    else:
        cold(args.old, args.new, args.files)
