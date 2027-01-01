"""Compare CLI restart from a saved file, with full paragraph and PDF checks."""
import csv
import os
from pathlib import Path
from runpy import run_path
import sys

tools = run_path(str(Path(__file__).resolve().parents[1] / "2026-12-30-typesetting-costs/pages.py"))
root = Path(sys.argv[1]).resolve()
assert not root.exists() and len(os.sched_getaffinity(0)) == 1
before, after = [Path(p).resolve(strict=True) for p in sys.argv[2:]]
tools["sources"](root)
source = root / "paper/article.yu"
original = source.read_text()
changed = original.replace("Notes on intervals", "Proof of intervals")
assert original != changed
answers = {original: {}, changed: {}}
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(["case", "trial", "engine", "cache", "wall_ns", "cpu_ns", "pages",
              "paragraphs", "sha256", "stored", "reused"])
cases = ["before", "off", "cold", "same", "edit", "Typst", "pdfLaTeX"]
for trial in range(4):
    for kind in cases if trial % 2 == 0 else reversed(cases):
        text = changed if kind in ("edit", "off") and trial % 2 else original
        source.write_text(text)
        os.utime(source, (1800000000, 1800000000))
        cache = root / "files" / (kind if kind != "cold" else f"cold-{trial}")
        os.environ["XDG_CACHE_HOME"] = str(cache)
        engine = kind if kind in ("Typst", "pdfLaTeX") else "Yuami"
        row = tools["sample"](root, "paper", engine, kind, before if kind == "before" else after,
                              trial, answers[text])
        images = list(cache.rglob("*.yuc"))
        assert len(images) == int(kind in ("cold", "same", "edit")), (trial, kind, images)
        length = reused = 0
        if images:
            image = images[0]
            length = image.stat().st_size
            reused = int(image.stat().st_mtime_ns == 10**18)
            assert bool(reused) == (trial > 0 and kind != "cold")
            os.utime(image, ns=(10**18, 10**18))
        out.writerow([*row, length, reused])
        sys.stdout.flush()
assert answers[original]["paper"] != answers[changed]["paper"]
