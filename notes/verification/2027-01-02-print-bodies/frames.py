"""Measure sibling VM costs of a change to the shared body accessors."""
import csv
import os
from pathlib import Path
import subprocess
import sys

cpu = int(os.environ.get("CPU", "10"))
os.sched_setaffinity(0, {cpu})
d = Path(sys.argv[1]).resolve()
rows = csv.writer(sys.stdout, lineterminator="\n")
rows.writerow(["case", "version", "trial", "cpu", "eval_ns", "cpu_ns", "rss_kib"])
for trial in range(4):
    for case in ("tail", "stack"):
        for version in ["before", "after"][::1 if trial % 2 == 0 else -1]:
            with subprocess.Popen([d / ("frames-" + version), case], stdout=subprocess.PIPE) as proc:
                _, status, usage = os.wait4(proc.pid, 0)
                proc.returncode = os.waitstatus_to_exitcode(status)
                assert proc.returncode == 0
                ns, peak = map(int, proc.stdout.read().split())
                rows.writerow([case, version, trial, cpu, ns,
                               round(1e9 * (usage.ru_utime + usage.ru_stime)), peak])
