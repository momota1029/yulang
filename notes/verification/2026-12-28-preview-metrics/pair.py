"""Alternate two persistent sessions. All transport and checks run outside the timer."""
from contextlib import ExitStack
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

TASKS = ("paths", "graphics")
VERSIONS = ("before", "after")


def schedule(mode):
    n = {"heap": 1, "time": 25}[mode]
    for i in range(n):
        yield "open", i
    yield "first", 0
    yield "reveal", 0
    for i in range(n):
        yield "edit", i
        yield "undo", i


def pair(work, source, fonts, task, mode, start):
    rows, seen = [], {}
    with ExitStack() as stack:
        out = Path(stack.enter_context(tempfile.TemporaryDirectory(dir=work)))
        procs = {}
        try:
            for v in VERSIONS:
                cmd = [work / f"{v}-{mode}", source / f"examples/yumark_{task}", out / v, fonts]
                proc = stack.enter_context(subprocess.Popen(
                    cmd, stdout=subprocess.PIPE, stdin=subprocess.PIPE, text=True))
                procs[v] = proc
                assert proc.stdout.readline() == "ready\n"
            for phase, i in schedule(mode):
                row = {"phase": phase, "sample": i}
                order = VERSIONS if (start + i) % 2 == 0 else VERSIONS[::-1]
                for v in order:
                    proc = procs[v]
                    (out / v).unlink(missing_ok=True)
                    print(phase, file=proc.stdin, flush=True)
                    label, numbers = proc.stdout.readline().split(" ", 1)
                    assert label == phase and proc.stdout.readline() == "done\n"
                    row[v] = json.loads(numbers)
                    assert len(row[v]) == (1 if mode == "time" else 5)
                if phase != "open":
                    a, b = [(out / v).read_bytes() for v in VERSIONS]
                    assert a and a == b, (task, phase, i, len(a), len(b))
                    assert a == seen.setdefault(phase, a), (task, phase, i)
                rows.append(row)
            assert seen["first"] == seen["undo"] != seen["edit"]
            assert seen["reveal"] != seen["first"]
            for proc in procs.values():
                proc.stdin.close()
                assert proc.wait(timeout=30) == 0
        finally:
            for proc in procs.values():
                if proc.poll() is None:
                    proc.kill()
    canvas = {k: [len(v), hashlib.sha256(v).hexdigest()] for k, v in seen.items()}
    print(json.dumps(dict(task=task, mode=mode, start=start, canvas=canvas, rows=rows)), flush=True)


if __name__ == "__main__":
    assert os.sched_getaffinity(0) == {8}
    assert not any(k.startswith("MIMALLOC_") for k in os.environ)
    _, work, source, fonts, mode, seed = sys.argv
    os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off", YUMARK_FONTS=fonts)
    for task in TASKS[::1 if seed == "0" else -1]:
        pair(Path(work), Path(source), Path(fonts), task, mode, (int(seed) + TASKS.index(task)) % 2)
