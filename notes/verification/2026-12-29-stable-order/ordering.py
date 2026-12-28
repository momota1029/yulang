"""Stable index permutations, medians and average ranks with ties."""
import csv
import os
from pathlib import Path
import statistics
import sys
from tempfile import TemporaryDirectory


def prepare(folder, case, mode="prepared", n=8192):
    # A mixture of ties, increasing and decreasing values. All means
    # of two observations and all ranks are exactly representable.
    xs = [((i*i*313 + 17*i) % 1021 - 448)*0.25 for i in range(n)]
    ids = sorted(range(n), key=xs.__getitem__)
    values = [xs[i] for i in ids]
    means = [0.0]*n
    start = 0
    while start < n:
        end = start + 1
        while end < n and values[start] == values[end]:
            end += 1
        for j in range(start, end):
            means[ids[j]] = 0.5*(start + 1 + end)
        start = end
    expr, answer = {
        "arg": ("order xs", ids),
        "arrange": ("sorted xs", values),
        "center": ("median xs", statistics.median(xs)),
        "positions": ("rank xs", means),
        "checked": ("checked xs", n),
    }[case]
    extra = """my checked(xs: list float) =
    for x in xs:
        if not (x-x == 0.0): builtin::abort "stats: expected finite values"
    builtin::length xs
""" if case == "checked" else ""
    src, out = (folder / f"{case}.{ext}" for ext in ("yu", "out"))
    src.write_text(rf"""use std::stats::*
my xs = (0..<{n}).map: \i -> (std::int::mod(i*i*313+17*i,1021)-448)*0.25
{extra}say 0
my p = {expr}
say 1
say p
""")
    out.write_text(f"0\n1\n{answer}\n")
    return src, out


def samples(lib, cases, repeat):
    sys.path.insert(0, str(Path.cwd() / "tools/script-time"))
    import compare
    from languages import worker
    from contextlib import ExitStack
    os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        compare.compile_worker(lib, folder / "run", "invocations.rs", externs=("mimalloc",),
                               cfgs=("prepared_columns",))
        os.sched_setaffinity(0, {8})
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(("task","length","block","ns"))
        for key in cases:
            task, n = key.split("-")
            src, out = prepare(folder, task, n=int(n))
            with ExitStack() as stack:
                proc = worker(stack, [folder/"run", src, out])
                for k in range(-1, repeat):
                    ns = compare.observe(proc, 0, 1)
                    writer.writerow([task, n, k, ns])
                    sys.stdout.flush()
                proc.stdin.close()
                assert proc.wait() == 0


if __name__ == "__main__":
    if sys.argv[1] == "--inputs":
        for task in sys.argv[4:]:
            prepare(Path(sys.argv[2]), task, n=int(sys.argv[3]))
    elif sys.argv[1] == "--report":
        with Path(sys.argv[2]).open() as f:
            rows=list(csv.DictReader(f))
        for key in dict.fromkeys((r["task"],r["length"]) for r in rows):
            group=[r for r in rows if (r["task"],r["length"])==key]
            assert [int(r["block"]) for r in group] == list(range(-1,len(group)-1))
            data=[int(r["ns"])/1e6 for r in group[1:]]
            print(*key,f"{statistics.median(data):.4f} ({min(data):.4f}–{max(data):.4f})")
    else:
        samples(Path(sys.argv[1]), sys.argv[3:], int(sys.argv[2]))
