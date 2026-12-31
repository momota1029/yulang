"""Compare fresh register programs with native OCaml List on one Linux CPU."""
from contextlib import ExitStack
import csv
import os
from pathlib import Path
from statistics import geometric_mean, median
from subprocess import PIPE, Popen, run
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "2026-12-31-first-traversal"))
from cold import cases, request, samples, sessions

engines = ("base", "jit", "ocaml")
clocks = ("ns", "cpu_ns")


def build_ocaml(root):
    # Use exactly the list producer, folds and maps from the warm comparison.
    peer = (here.parent / "2026-12-31-pair-traversals" / "peer.ml").read_text()
    workload, marker, _ = peer.partition("(* --check keeps the protocol")
    assert marker
    with TemporaryDirectory(dir=root) as work:
        folder = Path(work)
        (folder / "traversals.ml").write_text(workload)
        (folder / "peer.ml").write_text((here / "peer.ml").read_text())
        run(["ocamlopt", "-I", "+unix", "unix.cmxa", "traversals.ml", "peer.ml",
             "-o", root / "run-cold-ocaml"], cwd=folder, check=True)


def order(case, session, sample):
    # All six permutations, then a seventh with each position rotated
    # across sessions. Each engine is first seven times per case.
    seq = engines[::-1] if sample // 3 % 2 else engines
    n = (cases.index(case) + session + sample) % 3
    return seq[n:] + seq[:n]


def measure(root):
    assert len(os.sched_getaffinity(0)) == 1, "use taskset -c"
    folder = root / "cases"
    expected = {case: (folder / (case + ".out")).read_text() for case in cases}
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["case", "session", "sample", "order",
                     *(f"{k}_{clock}" for clock in clocks for k in engines)])
    for session in sessions:
        with ExitStack() as stack:
            jobs = {k: stack.enter_context(Popen(
                [root / ("run-cold-" + k)], cwd=folder, stdin=PIPE, stdout=PIPE,
                text=True, env=dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off")))
                for k in engines}
            for case in cases if session % 2 == 0 else reversed(cases):
                for sample in samples:
                    seq = order(case, session, sample)
                    times = {k: request(jobs[k], "run", case, expected[case]) for k in seq}
                    writer.writerow([case, session, sample, "-".join(seq),
                                     *(times[k][i] for i in range(len(clocks)) for k in engines)])
                sys.stdout.flush()
            if session == sessions[-1]:
                for p in jobs.values():
                    for case in cases:
                        request(p, "check", case, expected[case])
            for p in jobs.values():
                p.stdin.close()
                assert p.wait(timeout=10) == 0


def report(path):
    with path.open() as f:
        data = list(csv.DictReader(f))
    assert len(data) == len(cases) * len(sessions) * len(samples)
    print("clock case metric median min max")
    for clock in clocks:
        speedups, ratios = [], []
        for case in cases:
            times = {k: [] for k in engines}
            for session in sessions:
                group = [r for r in data if r["case"] == case and int(r["session"]) == session]
                assert [int(r["sample"]) for r in group] == list(samples)
                assert [r["order"] for r in group] == [
                    "-".join(order(case, session, i)) for i in samples]
                for k in engines:
                    values = [int(r[f"{k}_{clock}"]) for r in group]
                    assert min(values) > 0
                    times[k].append(median(values) / 1000)
            speedups.append([a / b for a, b in zip(times["base"], times["jit"])])
            ratios.append([a / b for a, b in zip(times["jit"], times["ocaml"])])
            for k in engines:
                summary(clock, case, k + "_us", times[k])
            summary(clock, case, "speedup", speedups[-1])
            summary(clock, case, "jit_over_ocaml", ratios[-1])
        for name, groups in (("speedup", speedups), ("jit_over_ocaml", ratios)):
            summary(clock, "geomean", name, [geometric_mean(v) for v in zip(*groups)])


def summary(clock, case, metric, values):
    print(clock, case, metric, *(round(f(values), 6) for f in (median, min, max)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("require assertions to verify the output and the first execution")
    if sys.argv[1] == "--build-ocaml":
        build_ocaml(Path(sys.argv[2]).resolve())
    else:
        path = Path(sys.argv[1]).resolve()
        measure(path) if path.is_dir() else report(path)
