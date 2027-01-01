"""Compare fresh machines after compilation, alternating versions on the same core."""
from contextlib import ExitStack
import csv
import os
import subprocess
import sys
from pathlib import Path


def cases(d):
    if os.environ.get("LONG_CASES") == "1":
        from runpy import run_path
        tools = Path(__file__).resolve().parents[1]
        pages = run_path(str(tools / "2026-12-30-typesetting-costs/pages.py"))
        pages["CASES"]["math"] = 192
        root = d / "large"
        pages["sources"](root)
        return {"equations": (root / "math/article.yu", 1),
                "paragraphs": (root / "long/article.yu", 1)}
    return {
        "math": (d / "input/math/article.yu", 1),
        "paper": (d / "input/paper/article.yu", 2),
        "rows": (Path(__file__).with_name("rows.yu"), 3),
        "fit": (Path("examples/22_variable_fit.yu"), 1),
        "effects": (Path("examples/10_effect_handler.yu"), 256),
        "moments": (Path("examples/15_grouped_moments.yu"), 256),
    }


assert len(os.sched_getaffinity(0)) == 1
d = Path(sys.argv[1]).resolve()
os.environ.update(YUMARK_FONTS=str(d/"fonts"), SOURCE_DATE_EPOCH="1800000000",
                  YUAMI_CACHE="off", YULANG_CACHE="off")
os.environ.pop("YUMARK_BODY_FONTS", None)
w = csv.writer(sys.stdout, lineterminator="\n")
w.writerow("case engine trial version calls wall_ns digest".split())
for name, (source, n) in cases(d).items():
    with ExitStack() as stack:
        workers = {}
        expected = None
        engine = None
        for version in sys.argv[3:]:
            p = stack.enter_context(subprocess.Popen([d/("worker-"+version),source],
                                    stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True))
            ready, route = p.stdout.readline().split()
            assert ready == "ready" and engine in (None, route)
            engine = route
            workers[version] = p
        for trial in range(1+int(sys.argv[2])):
            order = list(workers)
            if len(order) == 4:
                # Rotate a balanced Latin square, including each directed pair.
                order = [order[(trial+i)%4] for i in (0, 1, 3, 2)]
            elif trial % 2 == 1:
                order.reverse()
            for version in order:
                p = workers[version]
                print(n, file=p.stdin, flush=True)
                ns, digest = p.stdout.readline().split()
                assert expected in (None, digest), (name, trial, version)
                expected = digest
                w.writerow([name, engine, trial, version, n, ns, digest])
                sys.stdout.flush()
    assert all(p.returncode == 0 for p in workers.values())
