"""Measure complete processes on the two example articles, without caching rendered PDFs."""
import csv
import hashlib
import os
from pathlib import Path
import resource
from runpy import run_path
import subprocess
import sys
from time import monotonic_ns

tools = run_path("notes/verification/2026-12-30-typesetting-costs/pages.py")
root = Path(sys.argv[1]).resolve()
before, flushed, shared = (Path(p).resolve(strict=True) for p in sys.argv[2:5])
fonts = str(Path(sys.argv[5]).resolve(strict=True))
case = sys.argv[6]
assert case in ("paper", "math", "fonts")
paper = "paper" if case == "fonts" else case
assert not root.exists() and len(os.sched_getaffinity(0)) == 1
tools["sources"](root)
folder = root / paper
source = folder / "article.yu"
original = source.read_text()
edit = original.replace("Notes on intervals", "Proof of intervals")
assert original != edit
env = dict(os.environ, SOURCE_DATE_EPOCH="1800000000", LC_ALL="C")
for key in ("YUAMI_CACHE", "YULANG_CACHE", "YUMARK_FONTS", "YUMARK_BODY_FONTS"):
    env.pop(key, None)
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(["trial","engine","mode","wall_ns","cpu_ns","stored","reused","pages","paragraphs","sha256"])
seen = {}
pdfs = {}

def sample(k, name, mode, program):
    text = edit if mode == "edit" and k==0 else original
    source.write_text(text)
    os.utime(source, ns=(1800000000000000000,)*2)
    pdf = folder / "article.pdf"
    pdf.unlink(missing_ok=True)
    cache = root / "cache" / name / (str(k) if mode == "cold" else "warm")
    config = dict(env, XDG_CACHE_HOME=str(cache))
    if name == "staged" or case == "math":
        config["YUMARK_FONTS"] = fonts
    if name == "Typst":
        cmd = ["typst", "compile", "article.typ", pdf]
        config = env
    elif name == "pdfLaTeX":
        cmd = ["pdflatex","-no-shell-escape","-interaction=batchmode","-halt-on-error","article.tex"]
        config = env
        for ext in ("log","aux"):
            (folder / f"article.{ext}").unlink(missing_ok=True)
    else:
        cmd = [program, "article.yu", "-o", pdf]
    old = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = monotonic_ns()
    p = subprocess.run(cmd, cwd=folder, capture_output=True, env=config, timeout=40)
    wall = monotonic_ns() - start
    new = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = round((new.ru_utime+new.ru_stime-old.ru_utime-old.ru_stime)*1e9)
    assert not p.returncode, (cmd,p.stdout[-1200:],p.stderr[:1200])
    digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
    if digest not in seen:
        seen[digest] = tools["read_pages"](pdf, tools["CASES"][paper])
    pages, counts = seen[digest]
    assert pages == (4 if paper=="paper" else 3), (name,mode,pages,counts)
    size = reused = 0
    if program:
        assert digest == pdfs.setdefault(text,digest), (name,mode,digest,pdfs)
        images = list(cache.rglob("*.yuc"))
        assert len(images) == 1, (mode,name,images)
        image, = images
        size = image.stat().st_size
        reused = int(image.stat().st_mtime_ns == 10**18)
        assert bool(reused) == (k>0 and mode != "cold"), (mode,k,reused)
        os.utime(image,ns=(10**18,)*2)
    out.writerow([k,name,mode,wall,cpu,size,reused,pages,counts,digest])
    sys.stdout.flush()

if case == "paper":
    cases = [(name,mode,program) for mode in ("cold","edit")
             for name,program in (("before",before),("flushed",flushed),("shared",shared))]
    cases.extend([("staged","cold",shared),("staged","edit",shared),
                  ("Typst","run",None),("pdfLaTeX","run",None)])
elif case == "fonts":
    cases = [("flushed","edit",flushed),("staged","edit",flushed)]
else:
    cases = [("flushed","edit",flushed),("shared","edit",shared)]
for k in range(4):
    for row in cases if k%2 == 0 else reversed(cases):
        sample(k,*row)
assert pdfs[original] != pdfs[edit]
