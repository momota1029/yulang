"""One warm-up pair, then 16 alternating PDF process pairs, default allocator settings."""
import csv
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-28-paths-time"))
import measure

assert os.sched_getaffinity(0) == {8}
assert os.environ["YULANG_CACHE"] == os.environ["YUAMI_CACHE"] == "off"
assert not any(k.startswith("MIMALLOC_") for k in os.environ)
measure.REFERENCE = measure.TIP_REFERENCE
root = Path(sys.argv[1]).resolve()
with TemporaryDirectory(dir=root) as work:
    versions = ("before", "after")
    for trial in range(17):
        for version in (versions if trial % 2 else versions[::-1]):
            row = dict(kind="pdf", version=version, setting="default", trial=trial)
            sample = measure.measure(root, Path(work) / "one.pdf", row, sibling=True)
            if trial == 0 and version == "after":
                out = csv.DictWriter(sys.stdout, fieldnames=list(sample), lineterminator="\n")
                out.writeheader()
            out.writerow(sample)
            sys.stdout.flush()
