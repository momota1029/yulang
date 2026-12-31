#!/usr/bin/env python3
"""Build the native Linux CLI with function order learned from trusted Yuami inputs."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]


def build(features, order=None):
    # Use Cargo's actual artifact path, including a target triple if requested.
    args = ["cargo", "build" if order is None else "rustc", "--release", "--locked",
            "-p", "yu-core", "--features", features, "--bin", "yuami",
            "--message-format=json-render-diagnostics"]
    if order is not None:
        # Changing RUSTFLAGS would also change the standard header identity.
        # lld may discard duplicate COMDATs while resolving the order.
        args += ["--", "-C", "link-arg=-Xlinker", "-C", f"link-arg=--symbol-ordering-file={order}",
                 "-C", "link-arg=-Xlinker", "-C", "link-arg=--no-warn-symbol-ordering"]
    data = subprocess.check_output(args, cwd=ROOT, text=True)
    paths = {Path(msg["executable"]) for msg in map(json.loads, data.splitlines())
             if msg.get("reason") == "compiler-artifact" and msg.get("executable")
             and msg["target"]["name"] == "yuami"}
    if len(paths) != 1:
        raise ValueError("expected one Cargo executable for yuami")
    return paths.pop().resolve(strict=True)


def symbols(path):
    data = subprocess.check_output(["nm", "-Sn", "--defined-only", path], text=True)
    result = {}
    for line in data.splitlines():
        fields = line.split()
        if len(fields) == 4 and fields[2] in ("T", "t") and int(fields[1], 16):
            result[fields[3]] = int(fields[0], 16)
    if not result:
        raise ValueError(f"no text symbols in {path}, build without stripping")
    return result


def executed(lines, binary, table):
    active = False
    names = set()
    for line in lines:
        if line.startswith("ob="):
            active = line[3:].rstrip("\n") == str(binary)
        elif active and line.startswith("fn="):
            name = line[3:].rstrip("\n")
            if name in table:
                names.add(name)
    if not names:
        raise ValueError(f"no matching executable functions in trace for {binary}")
    return names


def ordered(table, profiles):
    # A long loop in one program should not drown out shared startup paths.
    # Keep the existing order within groups of equal coverage.
    counts = Counter()
    for profile in profiles:
        counts.update(profile)
    return sorted(counts, key=lambda name: (-counts[name], table[name], name))


def profile(binary, table, source, trace):
    subprocess.run(["valgrind", "--quiet", "--tool=callgrind", "--compress-strings=no",
                    "--compress-pos=no", "--demangle=no", f"--callgrind-out-file={trace}",
                    binary, "run", source], env=dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off"),
                   stdout=sys.stderr, check=True)
    with trace.open() as f:
        return executed(f, binary, table)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jit", action="store_true", help="include the native JIT")
    parser.add_argument("inputs", type=Path, nargs="+",
                        help="trusted .yu files to execute once each under Callgrind")
    args = parser.parse_args()
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        parser.error("this build helper targets native x86-64 Linux with lld")
    for tool in ("cargo", "valgrind", "nm"):
        if not shutil.which(tool):
            parser.error(f"{tool} is required")
    inputs = [p.resolve(strict=True) for p in args.inputs]
    features = "syntax,pdf,jit" if args.jit else "syntax,pdf"
    binary = build(features)
    table = symbols(binary)
    with tempfile.TemporaryDirectory(prefix="yuami-order-") as tmp:
        folder = Path(tmp).resolve()
        names = ordered(table, (profile(binary, table, p, folder / f"run-{i}")
                                for i, p in enumerate(inputs)))
        # A fresh path also invalidates Cargo's previous final link arguments.
        order = folder / "order.txt"
        order.write_text("".join(name + "\n" for name in names))
        result = build(features, order)
    # Recheck the linked file. Dead stripping and name changes can discard entries.
    linked = symbols(result)
    retained = [name for name in names if name in linked]
    if not retained:
        raise ValueError("no profiled symbols were retained in the linked executable")
    if sorted(retained, key=table.get) == sorted(retained, key=linked.get):
        print("warning: the matched functions are still in the same order", file=sys.stderr)
    before, after = (len({t[name] // 4096 for name in retained}) for t in [table, linked])
    print(f"{len(inputs)} inputs, {len(retained)}/{len(names)} symbols matched, "
          f"4 KiB regions containing their entry points {before} -> {after}", file=sys.stderr)
    print(result)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"build-ordered: {error}")
