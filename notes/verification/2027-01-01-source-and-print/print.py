"""CLI startup through PDF save and exit. Check every result outside the timer."""
import csv
from hashlib import sha256
import os
from pathlib import Path
from runpy import run_path
import shutil
import subprocess
import sys
from time import monotonic_ns

v = Path(__file__).resolve().parents[1]
pages = run_path(str(v / "2026-12-30-typesetting-costs/pages.py"))
d = Path(sys.argv[1]).resolve()
work = d / "print"
repeat = len(sys.argv) == 3 and sys.argv[2] == "reuse"
if not repeat:
    work.mkdir()
    pages["sources"](work)
    for name in ("pieces", "slide"):
        (work / name).mkdir()
        shutil.copy(v / f"2027-01-01-math-expansion/{name}.yu", work / name / "article.yu")
for key in ("YUAMI_CACHE", "YULANG_CACHE", "YUMARK_BODY_FONTS", "YUAMI_STANDARD_HEADERS"):
    os.environ.pop(key, None)
os.environ.update(YUMARK_FONTS=str(d / "fonts"), SOURCE_DATE_EPOCH="1800000000")
assert len(os.sched_getaffinity(0)) == 1
rows = csv.writer(sys.stdout, lineterminator="\n")
rows.writerow("trial case version mode wall_ns cpu_ns rss_kib pages bytes sha256".split())
expected = {}


def sample(case, version, mode, trial):
    folder = work / case
    dest = folder / "article.pdf"
    dest.unlink(missing_ok=True)
    if version == "typst":
        cmd = ["typst", "compile", "article.typ", dest]
    elif version == "pdflatex":
        cmd = ["pdflatex", "-no-shell-escape", "-interaction=batchmode", "-halt-on-error", "article.tex"]
        for suffix in ("aux", "log"):
            (folder / f"article.{suffix}").unlink(missing_ok=True)
    else:
        store = folder / version / str(trial if mode == "cold" else 0)
        store.mkdir(mode=0o700, parents=True, exist_ok=True)
        os.environ["XDG_CACHE_HOME"] = str(store)
        cmd = [d / f"yuami-{version}", "article.yu", "-o", dest]
    with (folder / "output").open("wb") as log:
        start = monotonic_ns()
        with subprocess.Popen(cmd, cwd=folder, stdout=log, stderr=subprocess.STDOUT) as proc:
            _, status, usage = os.wait4(proc.pid, 0)
            end = monotonic_ns()
            proc.returncode = os.waitstatus_to_exitcode(status)
        assert proc.returncode == 0 and dest.is_file(), (case, cmd, proc.returncode)
    if version in ("before", "after"):
        cache, = store.rglob("*.yuc")
        if mode == "reuse":
            assert cache.stat().st_mtime_ns == 10**18
        else:
            os.utime(cache, ns=(10**18, 10**18))
    pdf = dest.read_bytes()
    if version in ("before", "after"):
        assert expected.setdefault(case, pdf) == pdf, (case, version, mode, trial)
    if case in pages["CASES"]:
        count, _ = pages["read_pages"](dest, pages["CASES"][case])
    else:
        count = subprocess.check_output(["pdftotext", dest, "-"]).count(b"\f")
        assert count == 1
    cpu = round((usage.ru_utime + usage.ru_stime) * 1e9)
    rows.writerow([trial, case, version, mode, end-start, cpu, usage.ru_maxrss,
                   count, len(pdf), sha256(pdf).hexdigest()])
    sys.stdout.flush()


if repeat:
    for case in ("paper", "pieces"):
        for trial in range(6):
            for version in (("before", "after") if trial % 2 == 0 else ("after", "before")):
                sample(case, version, "reuse", trial)
    sys.exit()

for case in ("paper", "math", "pieces", "slide"):
    for trial in range(4):
        versions = ("before", "after") if trial % 2 == 0 else ("after", "before")
        for mode in (("cold", "reuse") if trial else ("seed",)):
            for version in versions:
                sample(case, version, mode, trial)
        if case in ("paper", "math"):
            for engine in ("typst", "pdflatex"):
                sample(case, engine, "cli", trial)
