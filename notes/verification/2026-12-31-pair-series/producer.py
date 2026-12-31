"""Use the same rotating six permutations as the first-call comparison."""
import csv
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from statistics import median
import sys

here = Path(__file__).resolve().parent
spec = spec_from_file_location("initial", here.parent / "2026-12-31-branch-rows/compare.py")
initial = module_from_spec(spec)
spec.loader.exec_module(initial)
initial.engines = ("base", "compact", "jit")
initial.cases = ("linear", "produce", "scan", "repeat")


def report(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == len(initial.cases)*len(initial.samples)*len(initial.sessions)
    print("case field median min max")
    for case in initial.cases:
        stats = {}
        for s in initial.sessions:
            group = [r for r in rows if r["case"] == case and int(r["session"]) == s]
            assert [int(r["sample"]) for r in group] == list(initial.samples)
            assert [r["order"] for r in group] == [
                "-".join(initial.order(case, s, i)) for i in initial.samples]
            for k in initial.engines:
                t = median(int(r[k+"_ns"]) for r in group) / 1000
                stats.setdefault(k+"_us", []).append(t)
            stats.setdefault("speedup", []).append(stats["base_us"][-1]/stats["jit_us"][-1])
        for field, data in stats.items():
            print(case, field, *(round(f(data), 4) for f in (median, min, max)))


p = Path(sys.argv[1]).resolve()
if p.is_dir():
    from tempfile import TemporaryDirectory
    with TemporaryDirectory(dir=p) as tmp:
        root = Path(tmp)
        (root / "cases").mkdir()
        for k in initial.engines:
            driver = "run-cold-" + k
            (root / driver).symlink_to(p / driver)
        for stem in initial.cases:
            source = p / ("cases" if stem in ("scan", "repeat") else "diag")
            for suffix in ("yu", "out"):
                name = stem + "." + suffix
                (root / "cases" / name).write_bytes((source / name).read_bytes())
        initial.measure(root)
else:
    report(p)
