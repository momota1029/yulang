"""Break on the unmodified CLI. Measure only scheduled time on the decoder thread."""
import csv
from hashlib import sha256
import os
from pathlib import Path
from runpy import run_path
import subprocess
import sys

d = Path(sys.argv[1]).resolve()
here = Path(__file__).resolve().parent
pages = run_path("notes/verification/2026-12-30-typesetting-costs/pages.py")
cpu = int(os.environ.get("CPU", "8"))
os.sched_setaffinity(0, {cpu})
os.environ.update(SOURCE_DATE_EPOCH="1800000000", YUMARK_FONTS=str(d / "fonts"))
for key in ("PRINT_RSS", "YUAMI_CACHE", "YULANG_CACHE", "YUMARK_BODY_FONTS", "YUAMI_STANDARD_HEADERS"):
    os.environ.pop(key, None)
root = d / "boundaries"
root.mkdir(mode=0o700)
pages["sources"](root)
stamps = ["start-decode", "start-inflate", "end-inflate", "start-load", "end-load",
          "start-link", "end-link", "start-prepare", "end-prepare", "end-decode",
          "start-execute", "end-execute"]
rows = csv.writer(sys.stdout, lineterminator="\n")
rows.writerow(["case", "version", "trial", "cpu", "inflate_ns", "columns_ns",
               "load_ns", "link_ns", "check_ns", "prepare_ns", "total_ns", "execute_ns",
               "pdf_sha256"])
hashes = {}


def measure(case, version, trial):
    cwd = root / case
    store = cwd / f"{version}-{trial}"
    store.mkdir(mode=0o700)
    os.environ["XDG_CACHE_HOME"] = str(store)
    pdf = cwd / "article.pdf"
    pdf.unlink(missing_ok=True)
    command = ["gdb", "-nx", "-q", "-batch", "-iex", "set auto-load off",
               "-x", here / "boundaries.py", "--args", d / version, "article.yu", "-o", pdf]
    proc = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, cwd=cwd, timeout=40)
    log = proc.stdout
    (store / "output").write_text(log)
    assert proc.returncode == 0 and "exited normally" in log and pdf.is_file(), log
    points = [line.split() for line in log.splitlines() if line.startswith("track ")]
    assert [p[1] for p in points] == stamps and len({p[2] for p in points}) == 1, log
    ns = [int(p[3]) for p in points]
    assert ns == sorted(ns) and not list(store.rglob("*.yuc"))
    digest = sha256(pdf.read_bytes()).hexdigest()
    assert hashes.setdefault(case, digest) == digest
    pages["read_pages"](pdf, pages["CASES"][case])
    rows.writerow([case, version, trial, cpu, ns[2]-ns[1], ns[3]-ns[2], ns[4]-ns[3],
                   ns[6]-ns[5], ns[7]-ns[6], ns[8]-ns[7], ns[9]-ns[0], ns[11]-ns[10],
                   digest])
    sys.stdout.flush()


for trial in range(6):
    for case in ("paper", "math"):
        for version in ["before", "after"][::1 if trial % 2 == 0 else -1]:
            measure(case, version, trial)
