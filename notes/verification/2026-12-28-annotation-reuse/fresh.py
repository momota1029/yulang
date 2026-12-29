"""Replay the four-condition process comparison with the current PDF digest."""
import csv
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-28-paths-time"))
import measure

assert os.sched_getaffinity(0) == {8}
assert os.environ["YULANG_CACHE"] == "off" and os.environ["YUMARK_FONTS"]
assert not any(k.startswith("MIMALLOC_") for k in os.environ)
measure.REFERENCE = measure.TIP_REFERENCE  # The pinned base includes PDF bookmarks.
root = Path(sys.argv[1]).resolve()
with TemporaryDirectory(dir=root) as work:
    for seq, row in enumerate(measure.schedule("holdout"), 1):
        sample = measure.measure(root, Path(work) / "one.pdf", row, sibling=True)
        if seq == 1:
            out = csv.DictWriter(sys.stdout, fieldnames=["seq", *sample], lineterminator="\n")
            out.writeheader()
        out.writerow(dict(seq=seq, **sample))
        sys.stdout.flush()
