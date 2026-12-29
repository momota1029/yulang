"""Compare fresh PDFs of text, mathematics, figures and an existing paper."""
import csv
from hashlib import sha256
import os
from pathlib import Path
from runpy import run_path
import subprocess
import sys
from time import monotonic_ns

repo = Path(__file__).resolve().parents[3]
ams = run_path(str(repo/"tools/check-yumark-ams-pagination.py"))


def fixtures():
    base = ams["YUMARK"].replace("std::mark::ams::*", "std::mark::ams::article::*").replace("write_article manuscript::get()", "amsart(size=10, manuscript::get())")
    for lm in (False, True):
        for f in ("definition_signs", "extension_formulas"):
            _, src = ams[f](ams["TEX"], base, lm)
            yield f"{f}-{int(lm)}", src
        for size in (10, 11, 12):
            top = "lmodern=true, " if lm else ""
            source = base.replace("size=10", f"{top}size={size}")
            source = source.replace("amsart(", "my norm arg = '$lr(|| \\arg; ||)$\namsart(")
            for i, sign in enumerate("⟶⟵⟷⟹⟸⟺↪↩↦⟼≔≕",1):
                source += f"Map {i}. Let $ x {sign} y $ and $ z_(x {sign} y) $ be given.\n\n"
            # See the short delimiter rows in the existing amsart checks.
            for base_expr in ("(a+b)", "norm(X_i-Y_i)", "fixed(| X_i-Y_i |)", "abs(X_i-Y_i)"):
                for tail in ("_2", "^2", "_2^n"):
                    term = base_expr + tail
                    source += f"Suppose $ d_i := {term} $ is constant.\n\n$$ f(x) = {term} $$\n\n"
            yield f"relations-{int(lm)}-{size}", source


def main():
    folder = Path(sys.argv[1]).resolve()
    commands = [Path(s).resolve(strict=True) for s in sys.argv[2:]]
    env = dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off", SOURCE_DATE_EPOCH="1800000000")
    folder.mkdir(parents=True,exist_ok=True)
    jobs = []
    for name, source in fixtures():
        path = folder/(name+".yu")
        path.write_text(source)
        jobs.append((name,path))
    for name in ("paths","graphics"):
        jobs.append((name,repo/f"examples/yumark_{name}/main.yu"))
    out=csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(["source","version","wall_ns","bytes","sha256"])
    for name,path in jobs:
        prev=None
        target=folder/(name+".pdf")
        for i,cli in enumerate(commands):
            target.unlink(missing_ok=True)
            start=monotonic_ns()
            run=subprocess.run([cli,path,"-o",target],env=env,capture_output=True,timeout=150,cwd=path.parent)
            time=monotonic_ns()-start
            if run.returncode or not target.exists():
                sys.stderr.buffer.write(run.stdout[:1000]+run.stderr[:1500])
                raise RuntimeError((name,i,run.returncode))
            data=target.read_bytes()
            if not data.startswith(b"%PDF-") or (prev is not None and (data,run.stdout,run.stderr)!=prev):
                raise ValueError((name,i))
            prev=(data,run.stdout,run.stderr)
            out.writerow([name,i,time,len(data),sha256(data).hexdigest()])
            sys.stdout.flush()


if __name__=="__main__":
    main()
