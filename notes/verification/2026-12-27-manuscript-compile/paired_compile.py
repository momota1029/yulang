"""Compile one manuscript repeatedly in two live processes. Fail on any output change."""
import argparse
import os
import subprocess
import sys
import tempfile
from contextlib import ExitStack
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "2026-12-26-yumark-render"))
from compare import paired


def compare(work, task):
    source = HERE.parents[2] / "examples" / f"yumark_{task}" / "main.yu"
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
        drivers = {}
        for name in ("before", "after"):
            drivers[name] = stack.enter_context(
                subprocess.Popen(
                    [work / f"driver-{name}", source, Path(tmp) / name],
                    text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                )
            )

        def run(name):
            proc = drivers[name]
            print(name, file=proc.stdin, flush=True)
            label, ns, *cpu = proc.stdout.readline().split()
            if label != name:
                raise ValueError(label)
            times = {"compile": int(ns)}
            if cpu:
                user, system = map(int, cpu)
                times.update(user=user, system=system)
            return (Path(tmp) / name).read_bytes(), times

        paired("compile_" + task, run)
        for proc in drivers.values():
            proc.stdin.close()
            if proc.wait(timeout=10):
                raise RuntimeError("compiler driver failed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", choices=["graphics", "paths"])
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    os.environ["YULANG_CACHE"] = "off"
    compare(args.work, args.task)
