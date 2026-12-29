"""Exercise the shared write loop and the numeric comparisons on 200k rows."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import sys

V = Path(__file__).resolve().parent.parent
for folder in ["column-scans", "selected-rows", "selected-values"]:
    sys.path.insert(0, str(V / ("2026-12-29-" + folder)))
sys.path.insert(0, str(Path.cwd() / "tools/script-time"))
from balance import measure, report
import filters
import pair


def prepare(folder, case, mode):
    if case in filters.CASES and case != "prefix":
        return filters.prepare(folder, case, mode)
    if case in pair.FORMS:
        return pair.prepare(folder, case, mode)
    if case in ("all", "none"):
        src = folder / (case + ".yu")
        out = src.with_suffix(".out")
        low = -2000.0 if case == "all" else 4000.0
        src.write_text(pair.DATA + f"""
say 0
my take a i = if xs[i] > {low}: a+[xs[i]] else: a
my p = (0..<200000).fold [90.25] take
say 1
say (builtin::length p, p[0], p[builtin::length p - 1])
""")
        count, last = (1, 90.25)
        if case == "all":
            count, last = (200_001, 0.25*((7919*199999) % 16381)-1024.0)
        out.write_text(f"0\n1\n({count}, 90.25, {last})\n")
        return src, out
    if mode == "shuffle":
        import extra
        return extra.prepare(folder, case)
    import summaries
    return summaries.prepare(folder, case, True)


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        cases = sys.argv[3:] or ["value", "index", "payload", "increasing", "prefix",
                                 "integer", "bools", "all", "none", "wvar", "mixed", "pairs"]
        tasks = [("shuffle", "wvar") if name == "mixed" else ("prepared", name)
                 for name in cases]
        with TemporaryDirectory() as tmp:
            measure(Path(tmp), list(map(Path, sys.argv[1:3])), tasks, prepare)
