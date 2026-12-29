"""Time a fresh register machine, then collect list and column counts separately."""
from contextlib import ExitStack
import csv
import os
from pathlib import Path
import statistics
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path.cwd() / "tools/script-time"))
import compare
from languages import worker


def run(folder, libs, names, prepare, samples=3):
    os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
    builds = []
    for i, lib in enumerate(libs):
        exe = folder / f"observe-{i}"
        compare.compile_worker(lib, exe, "invocations.rs", externs=("mimalloc",),
                               cfgs=("column_counts", "list_counts"))
        builds.append(exe)
    os.sched_setaffinity(0, {8})
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["case", "block", "first", "before", "after"])
    for name in names:
        src, out = prepare(folder, name)
        with ExitStack() as stack:
            procs = [worker(stack, [exe, src, out, label])
                     for label, exe in zip(["before", "after"], builds, strict=True)]
            for b in range(-1, samples):
                order = b % 2
                times = [0, 0]
                for i in (order, 1-order):
                    times[i] = compare.observe(procs[i], 0, 1)
                    assert times[i] > 0
                writer.writerow([name, b, order, *times])
            for p in procs:
                p.stdin.close()
                assert p.wait() == 0
        sys.stdout.flush()


def report(file):
    with file.open() as f:
        rows = list(csv.DictReader(f))
    for name in dict.fromkeys(r["case"] for r in rows):
        use = [r for r in rows if r["case"] == name and int(r["block"]) >= 0]
        assert [int(r["block"]) for r in use] == list(range(len(use)))
        a, b = [[int(r[k])/1e6 for r in use] for k in ("before", "after")]
        def describe(xs):
            return f"{statistics.median(xs):.4f} [{min(xs):.4f}, {max(xs):.4f}]"
        print(name, describe(a), "→", describe(b), f"{statistics.median(a)/statistics.median(b):.2f}x")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        from probe import write
        with TemporaryDirectory() as folder:
            run(Path(folder), list(map(Path, sys.argv[1:3])), ["base", "pick", "flat", "twice"],
                lambda folder, name: write(folder, name, 5000))
