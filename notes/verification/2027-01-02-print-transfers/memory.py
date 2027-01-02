"""Sample the RSS split in separate Linux CLI runs. No elapsed-time claims."""
import csv
import os
from pathlib import Path
import subprocess
import sys
from time import sleep

d = Path(sys.argv[1]).resolve()
cpu = os.environ.get("CPU", "8")
os.environ.update(SOURCE_DATE_EPOCH="1800000000", YUMARK_FONTS=str(d / "fonts"))
for key in ("YUAMI_STANDARD_HEADERS", "YUMARK_BODY_FONTS", "YUAMI_CACHE", "YULANG_CACHE"):
    os.environ.pop(key, None)
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow("case version trial samples hwm_kib rss_kib anon_kib file_kib shared_kib".split())
for case in ("math", "paper"):
    for n in range(2):
        for version in ["before", "after"][::1 if not n else -1]:
            root = d / f"memory-{case}-{version}-{n}"
            root.mkdir(mode=0o700)
            os.environ["XDG_CACHE_HOME"] = str(root)
            pdf = root / "article.pdf"
            proc = subprocess.Popen(["taskset", "-c", cpu, d/version, "article.yu", "-o", pdf],
                                    cwd=d/"input"/case)
            status = Path(f"/proc/{proc.pid}/status")
            rows = []
            while proc.poll() is None:
                try:
                    text = status.read_text().splitlines()
                except (FileNotFoundError, ProcessLookupError):
                    break
                info = {line.split(":")[0]: int(line.split()[1]) for line in text if line.endswith(" kB")}
                if "VmHWM" in info:
                    rows.append(tuple(info[k] for k in ("VmRSS", "RssAnon", "RssFile", "RssShmem", "VmHWM")))
                sleep(0.0005)
            assert proc.wait() == 0 and rows and not list(root.rglob("*.yuc"))
            assert pdf.read_bytes() == (d/f"access-before/{case}.pdf").read_bytes()
            out.writerow([case, version, n, len(rows), max(x[-1] for x in rows), *max(rows)[:4]])
