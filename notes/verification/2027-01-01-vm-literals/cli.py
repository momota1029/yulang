"""CLI process through PDF close and exit, then validate cache state and PDF bytes."""
import csv
from hashlib import sha256
import os
from pathlib import Path
from runpy import run_path
import subprocess
import sys
from time import monotonic_ns

d = Path(sys.argv[1]).resolve()
folder = d/sys.argv[2]
restart = os.environ.get("RESTART") == "1"
folder.mkdir(mode=0o700, exist_ok=restart)
tools = Path(__file__).resolve().parents[1]
pages = run_path(str(tools/"2026-12-30-typesetting-costs/pages.py"))
pages["sources"](folder)
for key in ["YUAMI_CACHE", "YULANG_CACHE", "YUAMI_STANDARD_HEADERS", "YUMARK_BODY_FONTS"]:
    os.environ.pop(key, None)
os.environ.update(YUMARK_FONTS=str(d/"fonts"), SOURCE_DATE_EPOCH="1800000000")
assert len(os.sched_getaffinity(0)) == 1
stamp = 10**18
w = csv.writer(sys.stdout, lineterminator="\n")
w.writerow("case mode version trial wall_ns cpu_ns rss_kib pages size digest".split())
for case in ("math", "paper"):
    expected = {}
    src = folder/case/"article.yu"
    text = src.read_text()
    edited = text.replace("Notes on intervals", "Notes on sequences")
    assert text != edited
    pdf = src.with_suffix(".pdf")
    for trial in range(1+int(sys.argv[3])):
        versions = sys.argv[4:]
        if restart:
            k = trial % len(versions)
            versions = versions[k:] + versions[:k]
        elif trial % 2:
            versions.reverse()
        for mode in (["same"] if restart else ["cold", "same", "edit"]):
            src.write_text(edited if mode=="edit" else text)
            for version in versions:
                cache = src.parent/version
                if trial == 0 and mode == "cold":
                    cache.mkdir(mode=0o700)
                os.environ["XDG_CACHE_HOME"] = str(cache)
                if mode=="cold":
                    for old in cache.rglob("*.yuc"):
                        old.unlink()
                pdf.unlink(missing_ok=True)
                start = monotonic_ns()
                with subprocess.Popen([d/version,src.name,"-o",pdf],cwd=src.parent) as p:
                    _, status, usage = os.wait4(p.pid,0)
                    elapsed = monotonic_ns()-start
                    p.returncode = os.waitstatus_to_exitcode(status)
                assert p.returncode == 0 and pdf.is_file()
                f, = cache.rglob("*.yuc")
                if mode=="cold":
                    os.utime(f,ns=(stamp,stamp))
                assert f.stat().st_mtime_ns == stamp
                data = pdf.read_bytes()
                assert expected.setdefault(mode=="edit", data) == data
                if mode=="edit":
                    assert data != expected[False]
                count, _ = pages["read_pages"](pdf,pages["CASES"][case])
                cpu = round((usage.ru_utime+usage.ru_stime)*1e9)
                w.writerow([case,mode,version,trial,elapsed,cpu,usage.ru_maxrss,count,
                            f.stat().st_size,sha256(data).hexdigest()])
                sys.stdout.flush()
