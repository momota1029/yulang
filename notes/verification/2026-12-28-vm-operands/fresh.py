"""Measure new math_pdf processes on Linux. Reject any PDF differing from the saved reference."""
import csv
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "2026-12-28-paths-time"))
from measure import RUSAGE, vm


def schedule():
    for trial in range(25):
        for i, task in enumerate(("paths", "graphics")):
            labels = ("before", "after")
            for label in (labels if (trial + i) % 2 else labels[::-1]):
                yield trial, task, label


def sample(root, pdf, reference, trial, task, version):
    pdf.unlink(missing_ok=True)
    command = [root / (version + "-pdf"), "--timings", "--flow",
               f"examples/yumark_{task}/main.yu", pdf]
    initial = vm(True)
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic_ns()
    process = subprocess.run(command, cwd=root / "before", capture_output=True, timeout=30)
    elapsed = time.monotonic_ns() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    final = vm(True)
    if process.returncode:
        raise RuntimeError(process.stderr.decode())
    if pdf.read_bytes() != reference:
        raise ValueError((task, version, trial, "PDF differs"))
    [report] = [line.removeprefix("timings_ns ") for line in process.stderr.decode().splitlines()
                if line.startswith("timings_ns ")]
    stages = json.loads(report)
    assert len(dict(stages)) == len(stages)
    row = dict(trial=trial, task=task, version=version, wall_ns=elapsed)
    row.update((key + "_ns", value) for key, value in stages)
    for name in RUSAGE:
        diff = getattr(after, name) - getattr(before, name)
        row[name] = round(diff * 1e6) if name.endswith("time") else diff
    row.update((key, final[key] - value) for key, value in initial.items())
    return row


def run(root):
    assert os.sched_getaffinity(0) == {8}
    assert not any(k.startswith("MIMALLOC_") for k in os.environ)
    os.environ.update(YUMARK_FONTS=str(root / "fonts"), YUAMI_CACHE="off", YULANG_CACHE="off")
    references = {}
    for task in ("paths", "graphics"):
        data = (root / f"{task}-before.pdf").read_bytes()
        assert data and data == (root / f"{task}-after.pdf").read_bytes()
        references[task] = data
    with tempfile.TemporaryDirectory(dir=root) as work:
        writer = None
        for trial, task, version in schedule():
            row = sample(root, Path(work) / "out.pdf", references[task], trial, task, version)
            if writer is None:
                writer = csv.DictWriter(sys.stdout, fieldnames=list(row), lineterminator="\n")
                writer.writeheader()
            writer.writerow(row)
            sys.stdout.flush()


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve())
