"""Compare isolated PDF writes with and without an archived manuscript."""
from pathlib import Path
from runpy import run_path
import csv
import hashlib
import os
import subprocess
import sys

cli = str(Path(sys.argv[1]).resolve())
root = Path(sys.argv[2]).resolve()
root.mkdir(mode=0o700)
cache = root/"cache"
cache.mkdir(mode=0o700)
env = dict(os.environ, SOURCE_DATE_EPOCH="1800000000", XDG_CACHE_HOME=str(cache),
           OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1")
for key in ("YUAMI_CACHE","YULANG_CACHE"):
    env.pop(key, None)
base = run_path(str(Path(__file__).resolve().parent / "edit.py"))["pages"]["ams"]["YUMARK"]
first = "First paragraph.\n\nLast paragraph.\n"
intro = base + first
formula = "$$ x^2+y^2 $$\n\n"
section = "# Results\n\n"
start = intro.replace("Introduction","Revised")
negative = r"$$ x + \missing_command() $$"
tests = [
    ("new-level", intro, intro+"## Results\n\nDetails.\n"),
    ("deep-title", intro, intro+"### Results\n\nDetails.\n"),
    ("target", intro, start+"##:item Reference\n\nDetails.\n"),
    ("heading-link", intro, intro+"#:item Results\n\nSee \\ref:item;.\n"),
    ("id-change", intro+"#:item Example\n", start+"##:name Another\n"),
    ("title-number", intro, intro+'# 1928 "$x$" and 65% of 88\n\nMore.\n'),
    ("same-heading", intro, intro.replace("Introduction","Other")+"# Other\n\nMore.\n"),
    ("first-display", intro, intro+formula),
    ("last-display", intro+formula, intro),
    ("insert-middle", intro, intro.replace(first, section+formula*2+first)),
    ("starts-with-display", intro, intro.replace("\\title:", formula+"\\title:")),
    ("new-after-first", intro+formula, start+formula*4),
    ("remove-two", intro+section*2+formula*2+first, start),
    ("move-display", intro+formula, start.replace(first, formula+first)),
    ("fixed-inline", intro+"The result is $x+1$.\n", start+formula+"The result is $y+4$.\n"),
    ("inline-edit", intro, intro+"The result is $x+1$.\n"),
    ("omit-all-headings", intro, intro.replace("# Introduction\n\n","")),
    ("first-heading", intro.replace("# Introduction\n\n",""), intro),
    ("undefined", intro, intro+negative),
    ("code", intro, intro+"\\missing_command()\n"),
    ("prefix", intro, intro.replace("write_article", "say 387\nwrite_article")),
]
out=csv.writer(sys.stdout,lineterminator="\n")
out.writerow(["case","image_unchanged","status","bytes","sha256"])

def run(src, share):
    (root/"article.yu").write_text(src)
    dest = root/"article.pdf"
    dest.unlink(missing_ok=True)
    settings=env if share else dict(env,YUAMI_CACHE="off",YULANG_CACHE="off")
    p = subprocess.run([cli,"article.yu","-o","article.pdf"], cwd=root, env=settings,
                       capture_output=True,timeout=120)
    return p.returncode,p.stdout,p.stderr,dest.read_bytes() if dest.exists() else b""

seeds={}
for name,old,src in tests:
    if old not in seeds:
        for f in cache.rglob("*.yuc"):
            f.unlink()
        v=run(old,True)
        assert v[0]==0,(name,v[2][:240])
        image,=cache.rglob("*.yuc")
        seeds[old]=image,image.read_bytes()
    image,data=seeds[old]
    image.write_bytes(data)
    got=run(src,True)
    same=image.read_bytes()==data
    expected=run(src,False)
    assert got==expected,(name,got[:3],expected[:3])
    bad=name in {"undefined","code"}
    assert (got[0]!=0)==bad and bool(got[3])!=bad,(name,got[:3])
    if name in {"heading-link","inline-edit","omit-all-headings","first-heading","prefix"}:
        assert not same,name
    elif not bad:
        assert same,name
    out.writerow([name,int(same),got[0],len(got[3]),hashlib.sha256(got[3]).hexdigest()])
    sys.stdout.flush()
