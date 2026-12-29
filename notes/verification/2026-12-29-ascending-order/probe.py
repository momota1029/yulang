"""Compare early exit and a count of adjacent inversions, without the merge."""
from contextlib import ExitStack
import csv
import os
from pathlib import Path
import random
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-column-scans"))
sys.path.insert(0, str(Path.cwd() / "tools/script-time"))
import balance
import compare
from languages import worker

CASES = ("sorted", "ties", "late")
LOOPS = {
    "exit": """    my $ok = true
    for i in 1..<n:
        if xs[i] < xs[i-1]:
            &ok = false
            last
    $ok""",
    "count": """    my $drops = 0
    for i in 1..<n:
        if xs[i] < xs[i-1]: &drops += 1
    $drops == 0""",
}


def prepare(folder, variant, case, n=65536):
    base = "builtin::int_div i 8"
    expr = {"ties": "std::int::mod(i*i*313+17*i,1021)", "sorted": base,
            "late": f"if i == {n-1}: 0 else: {base}"}[case]
    src = folder / f"{case}-{variant}.yu"
    src.write_text(rf"""my ascending(xs:list float) =
    my n = builtin::length xs
{LOOPS[variant]}
my xs = (0..<{n}).map: \i -> (({expr})-448)*0.25
say 0
my yes = ascending xs
say 1
say yes
""")
    out = src.with_suffix(".out")
    out.write_text("0\n1\n" + ("true\n" if case == "sorted" else "false\n"))
    return src, out


def samples(folder, lib):
    exe = folder / "runner"
    compare.compile_worker(lib, exe, "invocations.rs", externs=("mimalloc",),
                           cfgs=("prepared_columns",))
    os.sched_setaffinity(0, {8})
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("task", "block", "first", "before_0", "before_1", "after_0", "after_1"))
    for case in CASES:
        orders = [0, 1] * (balance.COUNT // 2)
        random.Random(20261229).shuffle(orders)
        with ExitStack() as stack:
            children = [worker(stack, [exe, *prepare(folder, v, case)]) for v in LOOPS]
            for b, i in enumerate([0, 1, *orders], -2):
                times = [[], []]
                for j in (i, 1-i, 1-i, i):
                    times[j].append(compare.observe(children[j], 0, 1))
                out.writerow((case, b, i, *times[0], *times[1]))
            for p in children:
                p.stdin.close()
                assert p.wait() == 0
            sys.stdout.flush()


if __name__ == "__main__":
    balance.COUNT = 24
    os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
    if sys.argv[1] == "--inputs":
        for v in LOOPS:
            for task in CASES:
                prepare(Path(sys.argv[2]), v, task)
    elif Path(sys.argv[1]).is_file():
        balance.report(Path(sys.argv[1]))
    else:
        with TemporaryDirectory() as tmp:
            samples(Path(tmp), Path(sys.argv[1]).resolve())
