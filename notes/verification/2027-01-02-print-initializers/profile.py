"""Record CPU stacks from release binaries. No debugger or instrumentation."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

d = Path(sys.argv[1]).resolve()
version = sys.argv[2]
cpu = int(os.environ.get("CPU", "8"))
os.sched_setaffinity(0, {cpu})
os.environ.update(SOURCE_DATE_EPOCH="1800000000", YUMARK_FONTS=str(d / "fonts"),
                  DEBUGINFOD_URLS="")
for key in ("YUAMI_CACHE", "YULANG_CACHE", "YUMARK_BODY_FONTS", "YUAMI_STANDARD_HEADERS"):
    os.environ.pop(key, None)
for trial in range(3):
    for case in ("paper", "math"):
        root = d / f"profile-{version}-{case}-{trial}"
        root.mkdir(mode=0o700)
        os.environ["XDG_CACHE_HOME"] = str(root)
        pdf = root / "article.pdf"
        command = ["perf", "record", "--no-buildid-cache", "-m", "128", "-F", "5003",
                   "-e", "task-clock:u", "--all-user", "--user-callchains", "--call-graph", "dwarf,8192",
                   "-o", root / "perf.data", "--", d / version, "article.yu", "-o", pdf]
        with (root / "log").open("w") as log:
            subprocess.run(command, cwd=d / "input" / case, stdout=log, stderr=log,
                           timeout=30, check=True)
        assert not list(root.rglob("*.yuc"))
        data = pdf.read_bytes()
        assert data == (d / f"profile-before-{case}-0/article.pdf").read_bytes()
        print(root.name, cpu, sha256(data).hexdigest(), flush=True)
