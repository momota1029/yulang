"""Separate the cost of opening a root from parsing and inference."""
from contextlib import ExitStack
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

work = Path(sys.argv[1]).resolve()
versions = ("before", "after")
os.environ["YULANG_CACHE"] = "off"
os.environ.pop("MIMALLOC_ALLOW_THP", None)
with TemporaryDirectory() as temp:
    for version in versions:
        counts = subprocess.check_output(
            [work / f"open-count-{version}"], input="", text=True, timeout=30
        )
        nodes, calls, requested, largest = map(int, counts.split())
        path = Path(temp) / version
        result = subprocess.run(
            [work / f"edit-largest-{version}", path], input=version + "\n", text=True,
            capture_output=True, check=True, timeout=30,
        )
        assert path.read_bytes() == (work / "edit-before.report").read_bytes()
        label, size = result.stderr.split()
        assert label == "largest"
        print(json.dumps(dict(version=version, nodes=nodes, calls=calls,
                              requested=requested, largest=largest, edit_largest=int(size))))

os.environ["MIMALLOC_ALLOW_THP"] = "0"
for reverse in (False, True):
    order = versions[::-1] if reverse else versions
    with ExitStack() as stack:
        drivers = {}
        for version in order:
            drivers[version] = stack.enter_context(subprocess.Popen(
                [work / f"open-{version}"], text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE
            ))
        for sample in range(4):
            for pos, version in enumerate(order[::-1] if sample % 2 else order):
                driver = drivers[version]
                print(version, file=driver.stdin, flush=True)
                tag, count, ns = driver.stdout.readline().split()
                assert tag == version and int(count) == nodes
                print(json.dumps(dict(version=version, reverse=reverse, sample=sample,
                                      position=pos, operations=128, total_ns=int(ns))))
        for driver in drivers.values():
            driver.stdin.close()
            assert driver.wait(timeout=10) == 0
