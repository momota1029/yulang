"""Pair isolated merge batches in opposite starting orders, checking the outputs."""
from contextlib import ExitStack
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

w = Path(sys.argv[1]).resolve()
other = sys.argv[2]
os.environ["MIMALLOC_ALLOW_THP"] = "0"
for task in ("graphics", "paths"):
    for reverse in (False, True):
        order = (other, "before") if reverse else ("before", other)
        with TemporaryDirectory() as directory, ExitStack() as stack:
            tmp = Path(directory)
            children = {
                v: stack.enter_context(subprocess.Popen(
                    [w / ("merge-" + v), w / (task + "-trace.txt"), tmp / v],
                    stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True))
                for v in order
            }
            try:
                for sample in range(4):
                    for pos, v in enumerate(order[::-1] if sample % 2 else order):
                        proc = children[v]
                        print(v, file=proc.stdin, flush=True)
                        name, ns = proc.stdout.readline().split()
                        assert name == v
                        if sample == 0:
                            digest = hashlib.sha256((tmp / v).read_bytes()).hexdigest()
                            if pos:
                                assert digest == previous
                            previous = digest
                        print(json.dumps(dict(task=task, reverse=reverse, sample=sample,
                                              position=pos, version=v, ns=int(ns), sha256=digest)))
            finally:
                for proc in children.values():
                    proc.stdin.close()
            for proc in children.values():
                assert proc.wait(timeout=10) == 0
