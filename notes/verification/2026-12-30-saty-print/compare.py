"""Compare process startup through PDF close. Do all output checks afterwards."""
from hashlib import sha256
import csv
import os
from pathlib import Path
import random
import resource
from runpy import run_path
import subprocess
import sys
from time import monotonic_ns

v = Path(__file__).resolve().parents[1]
pages = run_path(str(v / "2026-12-30-typesetting-costs/pages.py"))
cases = pages["CASES"]
tex = {"pdfLaTeX":"pdflatex", "LuaLaTeX":"lualatex", "XeLaTeX":"xelatex"}
epoch = 10**18

previous = run_path(str(v / "2026-12-30-print-languages/compare.py"))
saty = run_path(str(Path(__file__).with_name("article.py")))

def run(root, main, cli, rounds):
    assert len(os.sched_getaffinity(0)) == 1
    previous["prepare"](root)
    saty["satysfi"](root,cases)
    checked = {}
    jobs = [("Main","default"),("Yuami","off"),("Yuami","cold"),
            ("Yuami","same"),("Yuami","edit"),("Typst","default"),("SATySFi","default"),
            *[(engine,"default") for engine in tex]]
    rng = random.Random(165)
    digests = {}
    stored = {}
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["case","trial","engine","cache","wall_ns","cpu_ns","pages","paragraphs","sha256","stdout_bytes","cache_bytes"])

    def one(case,k,engine,mode):
        folder = root / engine / case if engine in ("LuaLaTeX","XeLaTeX") else root / case
        cache = root / "storage" / engine / mode / case
        if mode=="cold" or engine=="Main":
            cache = cache / str(k)
        env = dict(os.environ,SOURCE_DATE_EPOCH="1800000000",XDG_CACHE_HOME=str(cache))
        for key in ("YUAMI_CACHE","YULANG_CACHE"):
            env.pop(key,None)
        if mode=="off":
            env.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        cache.mkdir(mode=0o700, parents=True, exist_ok=True)
        if engine=="Typst":
            cmd = ["typst","compile","article.typ","article.pdf"]
        elif engine=="SATySFi":
            aux = folder / "article.satysfi-aux"
            if aux.exists():
                aux.replace(folder / "previous.satysfi-aux")
            cmd = ["satysfi","article.saty"]
        elif engine in tex:
            flags = ["-papersize=letter"] if engine=="XeLaTeX" else []
            cmd = [tex[engine],*flags,"-no-shell-escape","-interaction=batchmode","-halt-on-error","article.tex"]
            for ext in ("aux","log"):
                old = folder / ("article."+ext)
                if old.exists():
                    old.replace(folder / ("previous."+ext))
        else:
            cmd = [main if engine=="Main" else cli,"article.yu","-o","article.pdf"]
        dest = folder / "article.pdf"
        assert not dest.exists()
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        start = monotonic_ns()
        proc = subprocess.run(cmd,cwd=folder,env=env,capture_output=True,timeout=160)
        wall = monotonic_ns()-start
        end = resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu = round((end.ru_utime+end.ru_stime-usage.ru_utime-usage.ru_stime)*1e9)
        if proc.returncode or not dest.is_file():
            sys.stderr.buffer.write(proc.stdout[-400:]+proc.stderr[:950])
            raise ValueError((case,k,engine,mode,proc.returncode))
        if engine=="SATySFi":
            count,blocks = saty["check"](dest,cases[case],checked)
        else:
            count,blocks = pages["read_pages"](dest,cases[case])
        if k <= 0:
            info = subprocess.check_output(["pdfinfo", dest],timeout=30)
            assert b"612 x 792 pts" in info,(engine,case,info[-400:])
        digest = sha256(dest.read_bytes()).hexdigest()
        if engine in ("Main","Yuami") and k>=0:
            assert digest == digests.setdefault(case,digest),(case,engine,mode,k,digest,digests[case])
        dest.replace(folder/f"{engine}-{mode}.pdf")
        images = list(cache.rglob("*.yuc"))
        length = 0
        if engine in ("Main","Yuami") and mode!="off":
            image, = images
            length = image.stat().st_size
            previous = image.stat().st_mtime_ns==epoch
            assert previous==((mode=="same" and k>0) or (mode=="edit" and k>=0)),(case,k,mode,previous)
            if previous:
                assert length==stored[case,mode]
            else:
                stored[case,mode]=length
            os.utime(image,ns=(epoch,epoch))
        elif mode=="off":
            assert not images
        if k>=0:
            out.writerow([case,k,engine,mode,wall,cpu,count,blocks,digest,len(proc.stdout),length])
            sys.stdout.flush()

    # Seed only the edit slots with a different title. All timed jobs print
    # exactly the same title, rows and formulas. The edit slot must stay old.
    for name in cases:
        entry = root / name / "article.yu"
        original = entry.read_text()
        changed = original.replace("Notes on intervals","Proof of intervals")
        assert changed != original and len(changed)==len(original)
        entry.write_text(changed)
        os.utime(entry, ns=(epoch,epoch))
        one(name,-1,"Yuami","edit")
        entry.write_text(original)
        os.utime(entry, ns=(epoch,epoch))
    names = list(cases)
    for k in range(rounds+1):
        rng.shuffle(names)
        for case in names:
            rng.shuffle(jobs)
            for engine,mode in jobs:
                one(case,k,engine,mode)

if __name__=="__main__":
    if len(sys.argv)==2:
        pages["summary"](Path(sys.argv[1]))
    else:
        run(*[Path(s).resolve() for s in sys.argv[1:4]],int(sys.argv[4]))
