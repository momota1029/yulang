"""Alternate new processes on the same core. Validate PDF bytes and cache after each."""
import csv
from hashlib import sha256
import os
from pathlib import Path
from runpy import run_path
import subprocess
import sys
from time import monotonic_ns

tools = Path(__file__).resolve().parents[1]
pages = run_path(str(tools / "2026-12-30-typesetting-costs/pages.py"))
d = Path(sys.argv[1]).resolve()
embedded = sys.argv[2] == "embedded"
work = d / ("primary" if embedded else sys.argv[2])
if not embedded:
    work.mkdir(mode=0o700)
pages["sources"](work)
for key in ("YUAMI_CACHE", "YULANG_CACHE", "YUMARK_BODY_FONTS", "YUAMI_STANDARD_HEADERS"):
    os.environ.pop(key, None)
os.environ.update(YUMARK_FONTS=str(d / "fonts"), SOURCE_DATE_EPOCH="1800000000")
assert len(os.sched_getaffinity(0)) == 1
rows = csv.writer(sys.stdout, lineterminator="\n")
rows.writerow("trial case version mode wall_ns cpu_ns rss_kib pages cache_bytes pdf_sha256".split())
expected = {}
stamp = 10**18


def sample(case, version, mode, trial):
    folder = work / case
    dest = folder / "article.pdf"
    dest.unlink(missing_ok=True)
    size = 0
    if version == "typst":
        cmd = ["typst", "compile", "article.typ", dest]
    elif version == "pdflatex":
        cmd = ["pdflatex", "-no-shell-escape", "-interaction=batchmode", "-halt-on-error", "article.tex"]
        for suffix in ("aux", "log"):
            (folder / f"article.{suffix}").unlink(missing_ok=True)
    else:
        store = folder / ("full-" + version if embedded else version) / str(trial)
        if mode == "cold":
            store.mkdir(mode=0o700, parents=True, exist_ok=False)
        os.environ["XDG_CACHE_HOME"] = str(store)
        exe = ("full-" if embedded else "yuami-") + version
        cmd = [d / exe, "article.yu", "-o", dest]
    with (folder / "output").open("wb") as log:
        start = monotonic_ns()
        with subprocess.Popen(cmd, cwd=folder, stdout=log, stderr=subprocess.STDOUT) as proc:
            _, status, usage = os.wait4(proc.pid, 0)
            end = monotonic_ns()
            proc.returncode = os.waitstatus_to_exitcode(status)
        assert proc.returncode == 0 and dest.is_file(), (case, cmd, proc.returncode)
    if embedded:
        assert not list(store.rglob("*.yuc")), (case, version, trial)
    elif mode != "cli":
        cache, = store.rglob("*.yuc")
        size = cache.stat().st_size
        if mode == "cold":
            os.utime(cache, ns=(stamp, stamp))
        else:
            assert cache.stat().st_mtime_ns == stamp, (case, version, mode)
    pdf = dest.read_bytes()
    if mode != "cli":
        key = (case, mode == "edit")
        assert expected.setdefault(key, pdf) == pdf, (case, version, mode, trial)
        if mode == "edit":
            assert pdf != expected[case, False]
    count, _ = pages["read_pages"](dest, pages["CASES"][case])
    cpu = round((usage.ru_utime + usage.ru_stime) * 1e9)
    rows.writerow([trial, case, version, mode, end-start, cpu, usage.ru_maxrss,
                   count, size, sha256(pdf).hexdigest()])
    sys.stdout.flush()


for case in ("paper", "math"):
    article = work / case / "article.yu"
    text = article.read_text()
    edited = text.replace("Notes on intervals", "Notes on sequences")
    assert edited != text
    for trial in range(4):
        versions = ("before", "after") if trial % 2 == 0 else ("after", "before")
        article.write_text(text)
        for mode in (("cold",) if embedded else ("cold", "same", "edit")):
            if mode == "edit":
                article.write_text(edited)
            for version in versions:
                sample(case, version, mode, trial)
        if not embedded and len(sys.argv) == 3:
            for engine in ("typst", "pdflatex"):
                sample(case, engine, "cli", trial)
