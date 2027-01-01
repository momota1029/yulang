"""Compare two paths in the same native distribution on new manuscripts."""

import csv
import os
from pathlib import Path
from runpy import run_path
import sys

pages = run_path("notes/verification/2026-12-30-typesetting-costs/pages.py")
work = Path(sys.argv[1]).resolve()
binary = Path(sys.argv[2]).resolve(strict=True)
assert len(os.sched_getaffinity(0)) == 1
os.environ.update(
    SOURCE_DATE_EPOCH="1800000000", LC_ALL="C", YUMARK_FONTS=str(work / "fonts")
)
os.environ.pop("YUMARK_BODY_FONTS", None)

writer = csv.writer(sys.stdout, lineterminator="\n")
writer.writerow("article trial engine mode wall_ns cpu_ns pages paragraphs sha256".split())
pair = [("compile", "off"), ("embedded", "on")]
digests = set()
for trial in range(4):
    root = work / f"run-{trial}"
    root.mkdir()
    pages["sources"](root)
    for article, count in [("paper", 4), ("math", 3)]:
        cache = root / article / "cache"
        os.environ["XDG_CACHE_HOME"] = str(cache)
        file = root / article / "article.yu"
        title = f"Notes on intervals {trial}"
        file.write_text(file.read_text().replace("Notes on intervals", title))
        os.utime(file, ns=(1_800_000_000_000_000_000,) * 2)
        seen = {}
        for name, mode in pair if trial % 2 == 0 else reversed(pair):
            row = pages["sample"](root, article, name, mode, binary, trial, seen)
            assert row[6] == count
            # The ordinary first compile of these writers publishes a .yuc.
            assert not list(cache.rglob("*.yuc")), "unexpected fallback"
            writer.writerow(row)
            sys.stdout.flush()
        assert seen[article] not in digests, "unchanged PDF after changing the title"
        digests.add(seen[article])
