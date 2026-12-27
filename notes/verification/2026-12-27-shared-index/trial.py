"""Run from the project root. The three versions use independent processes."""
import argparse
from contextlib import ExitStack
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "2026-12-27-rowan-comparison"))
from compare import command, memory

TASKS = ("graphics", "paths", "edit")


def open_memory(work, temp, version):
    counts = subprocess.check_output(
        [work / f"open-count-{version}"], input="", text=True, timeout=30
    )
    nodes, calls, requested, largest = map(int, counts.split())
    path = temp / version
    setup = subprocess.check_output(
        [work / f"setup-count-{version}", path], input=version + "\n", text=True, timeout=30
    )
    assert path.read_bytes() == (work / "edit-before.report").read_bytes()
    keys, values, _ = setup.splitlines()
    counts = dict(zip(keys.split(), map(int, values.split()), strict=True))
    print(json.dumps(dict(task="setup", version=version, **counts)))
    path.unlink()
    result = subprocess.run(
        [work / f"edit-largest-{version}", path], input=version + "\n", text=True,
        capture_output=True, check=True, timeout=30,
    )
    assert path.read_bytes() == (work / "edit-before.report").read_bytes()
    label, size = result.stderr.split()
    assert label == "largest" and nodes == 13330
    print(json.dumps(dict(task="open", version=version, nodes=nodes, calls=calls,
                          requested_bytes=requested, largest=largest, edit_largest=int(size))))


def measure(work, temp, task, batch, mode, versions):
    if batch:
        versions = versions[::-1]
    if task != "open":
        expected = (work / f"{task}-before.report").read_bytes()
        digest = hashlib.sha256(expected).hexdigest()
    with ExitStack() as stack:
        drivers = {}
        for version in versions:
            cmd = ([work / f"open-{version}"] if task == "open" else
                   command(work, task, version, temp / version, False))
            drivers[version] = stack.enter_context(subprocess.Popen(
                cmd, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE
            ))
        try:
            for sample in range(4):
                # Sample 0 warms the processes up. Each of the six permutations
                # occurs once in samples 1..3 over the two batches.
                order = versions[sample:] + versions[:sample]
                for pos, version in enumerate(order):
                    proc = drivers[version]
                    output = temp / version
                    output.unlink(missing_ok=True)
                    print(version, file=proc.stdin, flush=True)
                    label, *times = proc.stdout.readline().split()
                    assert label == version
                    row = dict(task=task, thp=mode, batch=batch, sample=sample,
                               position=pos, version=version)
                    if task == "open":
                        count, elapsed = map(int, times)
                        assert count == 13330
                        row.update(operations=128, ns=dict(elapsed=elapsed))
                    else:
                        if output.read_bytes() != expected:
                            raise ValueError((task, version, sample))
                        keys = ["elapsed", "user", "system"]
                        if task == "edit":
                            keys.append("setup")
                        row.update(ns=dict(zip(keys, map(int, times), strict=True)), sha256=digest)
                    print(json.dumps(row), flush=True)
        finally:
            for proc in drivers.values():
                proc.stdin.close()
        for proc in drivers.values():
            if proc.wait(timeout=15):
                raise RuntimeError(proc.args)


def run(work, mode, lookup):
    versions = ("before", "after", "tuned") if lookup else ("before", "flat", "after")
    os.environ["YULANG_CACHE"] = "off"
    os.environ.pop("MIMALLOC_ALLOW_THP", None)
    with TemporaryDirectory() as directory:
        temp = Path(directory)
        if mode == "memory":
            if lookup:
                versions = ("tuned",)
            for task in TASKS:
                for version in versions:
                    memory(work, temp, task, version)
            for version in versions:
                open_memory(work, temp, version)
            return
        if mode == "off":
            os.environ["MIMALLOC_ALLOW_THP"] = "0"
        elif mode != "default":
            raise ValueError(mode)
        tasks = (*TASKS, "open") if mode == "off" and not lookup else TASKS
        for batch in range(2):
            for task in reversed(tasks) if batch else tasks:
                measure(work, temp, task, batch, mode, versions)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("mode", choices=("memory", "default", "off"))
    parser.add_argument("--lookup", action="store_true", help="compare the combined lookup")
    args = parser.parse_args()
    run(args.work.resolve(), args.mode, args.lookup)
