"""A writer supplied by the manuscript. Test uncached execution separately."""
import csv
from hashlib import sha256
import os
from pathlib import Path
from runpy import run_path
import subprocess
import sys
from time import monotonic_ns

here = Path(__file__).resolve().parent
d = Path(sys.argv[1]).resolve()
pages = run_path(str(here.parent / "2026-12-30-typesetting-costs/pages.py"))
pages["CASES"]["math"] = 192
root = d / "custom"
root.mkdir(mode=0o700)
pages["sources"](root)
for key in ["YUAMI_CACHE", "YULANG_CACHE", "YUMARK_BODY_FONTS", "YUAMI_STANDARD_HEADERS"]:
    os.environ.pop(key, None)
os.environ.update(YUMARK_FONTS=str(d/"fonts"), SOURCE_DATE_EPOCH="1800000000")
assert len(os.sched_getaffinity(0)) == 1
rows = csv.writer(sys.stdout, lineterminator="\n")
rows.writerow("trial case version mode wall_ns cpu_ns rss_kib pages cache_bytes pdf_sha256".split())
for case in ["paper", "math"]:
    folder = root / case
    src = folder / "article.yu"
    body = src.read_text().split("...\n\n", 1)[1]
    src.write_text("""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(equations="section", tags="right", manuscript::get())

...

""" + body)
    pdf = folder / "article.pdf"
    expected = None
    for trial in range(4):
        for mode in ["off", "cold", "same"]:
            for version in (["before","after"] if trial % 2 == 0 else ["after","before"]):
                env = os.environ.copy()
                cache = folder / version / str(trial)
                env["XDG_CACHE_HOME"] = str(cache)
                if mode == "off":
                    env["YUAMI_CACHE"] = "off"
                    cache.mkdir(mode=0o700, parents=True)
                pdf.unlink(missing_ok=True)
                cmd = [d/("yuami-"+version), src.name, "-o", pdf]
                with (folder/"log").open("wb") as log:
                    start = monotonic_ns()
                    with subprocess.Popen(cmd,cwd=folder,env=env,stdout=log,stderr=subprocess.STDOUT) as p:
                        _, status, usage = os.wait4(p.pid,0)
                        elapsed = monotonic_ns()-start
                        p.returncode = os.waitstatus_to_exitcode(status)
                assert p.returncode == 0 and pdf.is_file(), (version, case, mode)
                size = 0
                if mode == "off":
                    assert not list(cache.rglob("*.yuc"))
                else:
                    file, = cache.rglob("*.yuc")
                    size = file.stat().st_size
                    if mode == "cold":
                        os.utime(file,ns=(10**18,10**18))
                    else:
                        assert file.stat().st_mtime_ns == 10**18
                data = pdf.read_bytes()
                if expected is None:
                    expected = data
                assert data == expected
                n, _ = pages["read_pages"](pdf, pages["CASES"][case])
                cpu = round((usage.ru_utime + usage.ru_stime)*1e9)
                rows.writerow([trial, case, version, mode, elapsed, cpu, usage.ru_maxrss,
                               n, size, sha256(data).hexdigest()])
                sys.stdout.flush()
