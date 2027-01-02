"""Profile a print, an exact restart and only the VM writer on a single CPU."""
import csv
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import time

root = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2]).resolve()
cpu = int(os.environ.get("CPU", "10"))
os.sched_setaffinity(0, [cpu])
os.environ.update(SOURCE_DATE_EPOCH="1800000000", YUMARK_FONTS=str(root/"fonts"))
for key in ("YUAMI_CACHE", "YULANG_CACHE", "YUMARK_BODY_FONTS", "YUAMI_STANDARD_HEADERS",
            "PERF_GATE", "YUAMI_BUILD_PROFILE"):
    os.environ.pop(key, None)
perf = ["perf", "record", "-q", "--no-buildid-cache", "-m", "512",
        "-F", "3001", "-e", "task-clock:u", "--all-user", "--user-callchains", "-g"]
results = {}


def run(cwd, args, name, profile=False, gate=False, payload=None):
    if profile:
        control = ["--control=fifo:control,ack", "-D", "-1"] if gate else []
        args = perf + control + ["-o", root/(name + ".data"), "--"] + args
    begin = time.perf_counter_ns()
    p = subprocess.run(args, cwd=cwd, capture_output=True, input=payload, timeout=40)
    elapsed = time.perf_counter_ns() - begin
    (root/(name + ".log")).write_bytes(p.stderr)
    if p.returncode:
        sys.exit(p.stderr.decode()[-2000:])
    return elapsed, p.stdout


def cli(case, trial, profile, writer):
    cwd = root/"input"/case
    cache = root / f"cache-{case}-{int(profile)}-{trial}"
    cache.mkdir(mode=0o700)
    os.environ["XDG_CACHE_HOME"] = str(cache)
    pdf = cwd/"article.pdf"
    for mode in ["cold", "same"]:
        name = f"{case}-{mode}-{trial}" + ("" if profile else "-time")
        pdf.unlink(missing_ok=True)
        spent, stdout = run(cwd, [root/"yuami", "article.yu", "-o", "article.pdf"], name, profile)
        assert not stdout
        binary = pdf.read_bytes()
        assert binary.startswith(b"%PDF-") and results.setdefault(case, binary) == binary
        entry, = cache.rglob("*.yuc")
        if mode == "cold":
            os.utime(entry, ns=(10**18, 10**18))
            saved = entry.stat()
        else:
            assert saved.st_mtime_ns == entry.stat().st_mtime_ns == 10**18
            assert saved.st_ino == entry.stat().st_ino
        if not profile:
            writer.writerow((case, mode, trial, spent, len(binary), saved.st_size,
                             hashlib.sha256(binary).hexdigest()))
    print(case, "sample" if profile else "wall", trial, flush=True)


def worker(case, n, writer):
    wd = root/"vm"/case
    wd.mkdir(parents=True)
    src = root/"input"/case/"article.yu"
    for fifo in ("control", "ack"):
        os.mkfifo(wd/fifo)
    cache = root / f"cache-{case}-1-3"
    os.environ["XDG_CACHE_HOME"] = str(cache)
    entry, = cache.rglob("*.yuc")
    saved = entry.stat()
    for profile, times in [(False, 3), (True, n)]:
        if profile:
            os.environ["PERF_GATE"] = str(wd)
        name = case + "-writer" + ("" if profile else "-time")
        _, stdout = run(wd, [root/"worker", src], name, profile, True, b"1\n" * (1 + times))
        rows = stdout.decode().splitlines()
        assert rows[0] == "ready writer" and len(rows) == times + 2
        for trial, row in enumerate(rows[1:]):
            elapsed, digest = row.split()
            assert results.setdefault(case + "-writer", digest) == digest
            if not profile:
                writer.writerow((case, "writer", trial, elapsed, "", "", digest))
        assert saved.st_mtime_ns == entry.stat().st_mtime_ns == 10**18
        assert saved.st_ino == entry.stat().st_ino
        os.environ.pop("PERF_GATE", None)
        print(case, name, times, flush=True)


with (out/"wall.csv").open("x") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow(("case", "mode", "trial", "wall_ns", "pdf_bytes", "cache_bytes", "sha256"))
    for profile in (False, True):
        for trial in range(1 if profile else 0, 4):
            for case in ("math", "paper"):
                cli(case, trial, profile, writer)
                f.flush()
    for case, times in [("math", 30), ("paper", 90)]:
        worker(case, times, writer)
        f.flush()
