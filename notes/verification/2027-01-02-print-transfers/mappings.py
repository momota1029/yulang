"""Inspect executable mappings during one formula run per version on Linux."""
import csv
import os
from pathlib import Path
import re
import subprocess
import sys
from time import sleep

d = Path(sys.argv[1]).resolve()
os.environ.update(SOURCE_DATE_EPOCH="1800000000", YUMARK_FONTS=str(d / "fonts"))
for key in ("YUAMI_STANDARD_HEADERS", "YUMARK_BODY_FONTS", "YUAMI_CACHE", "YULANG_CACHE"):
    os.environ.pop(key, None)
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow("version perms offset size_kib rss_kib file_pmd_kib".split())
for version in ("before","after"):
    root = d / f"mappings-{version}"
    root.mkdir(mode=0o700)
    os.environ["XDG_CACHE_HOME"] = str(root)
    pdf = root / "article.pdf"
    p = subprocess.Popen(["taskset","-c",os.environ.get("CPU", "8"), d/version,"article.yu","-o",pdf],
                         cwd=d/"input/math")
    proc = Path("/proc") / str(p.pid)
    best = []
    while p.poll() is None:
        try:
            status = (proc / "status").read_text()
            m = re.search(r"RssAnon:\s+(\d+)", status)
            if m and int(m[1]) > 74000:
                rows = []
                for block in re.split(r"(?m)^(?=[a-f0-9]+-[a-f0-9]+ )", (proc/"smaps").read_text()):
                    lines = block.splitlines()
                    if not lines or not lines[0].endswith(" "+str(d/version)):
                        continue
                    perms, offset = lines[0].split()[1:3]
                    info = {line.split(":")[0]: int(line.split()[1]) for line in lines[1:] if line.endswith(" kB")}
                    rows.append([version, perms, offset, info["Size"], info["Rss"], info["FilePmdMapped"]])
                if sum(x[4] for x in rows) > sum(x[4] for x in best):
                    best = rows
        except (FileNotFoundError, ProcessLookupError):
            break
        sleep(0.001)
    assert p.wait() == 0 and best and not list(root.rglob("*.yuc"))
    assert pdf.read_bytes() == (d/"access-before/math.pdf").read_bytes()
    out.writerows(best)
