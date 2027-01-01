"""Time paired CLI launches. Use a different title to seed the editable tape."""
import csv
import os
from pathlib import Path
from runpy import run_path
import sys

pages = run_path("notes/verification/2026-12-30-typesetting-costs/pages.py")
work = Path(sys.argv[1]).resolve()
scenario = sys.argv[2]
case = "paper" if scenario == "auto" else scenario
assert case in ("paper", "math") and len(os.sched_getaffinity(0)) == 1
root = work / ("run-" + scenario)
root.mkdir()
pages["sources"](root)
file = root / case / "article.yu"
original = file.read_text()
seed = original.replace("Notes on intervals", "Proof of intervals")
assert original != seed
os.environ.update(SOURCE_DATE_EPOCH="1800000000", LC_ALL="C", YUMARK_FONTS=str(work/"fonts"))
if scenario == "auto":
    os.environ.pop("YUMARK_FONTS")
os.environ.pop("YUMARK_BODY_FONTS", None)
writer = csv.writer(sys.stdout, lineterminator="\n")
writer.writerow(["trial","engine","mode","wall_ns","cpu_ns","stored","reused","pages","paragraphs","sha256"])
proofs = {original: {}, seed: {}}
pairs = [(mode, name) for mode in ("cold", "edit") for name in ("base", "compact")]
for trial in range(4):
    for mode, name in pairs if trial % 2 == 0 else reversed(pairs):
        cache = root / "cache" / (str(trial) if mode == "cold" else "warm")
        os.environ["XDG_CACHE_HOME"] = str(cache)
        text = seed if mode == "edit" and trial == 0 else original
        file.write_text(text)
        os.utime(file, ns=(1800000000000000000,)*2)
        _, k, engine, _, wall, cpu, count, rows, digest = pages["sample"](
            root, case, name, mode, work/name, trial, proofs[text])
        assert count == (4 if case == "paper" else 3)
        image, = (cache/name).rglob("*.yuc")
        reused = image.stat().st_mtime_ns == 10**18
        assert reused == (trial > 0 and mode == "edit"), (mode, name, trial, reused)
        writer.writerow([k,engine,mode,wall,cpu,image.stat().st_size,int(reused),count,rows,digest])
        sys.stdout.flush()
        os.utime(image, ns=(10**18,)*2)
assert proofs[seed] != proofs[original]
