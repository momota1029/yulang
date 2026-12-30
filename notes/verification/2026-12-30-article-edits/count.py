"""Count user-space instructions in a CLI print using a fresh cache per build."""
from pathlib import Path
from runpy import run_path
import csv
import os
import re
import subprocess
import sys

def counts(root, builds, cases):
    edit = run_path(str(Path(__file__).resolve().with_name("edit.py")))
    root.mkdir(mode=0o700)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("engine","edit","instructions","pages","sha256","cache_unchanged"))
    checked = {}
    for name, binary in builds.items():
        work = root / name
        work.mkdir(mode=0o700)
        env = dict(os.environ, SOURCE_DATE_EPOCH="1800000000", OMP_NUM_THREADS="1",
                   OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", XDG_CACHE_HOME=str(work))
        for k in ("YUAMI_CACHE","YULANG_CACHE"):
            env.pop(k,None)
        src = work / "article.yu"
        pdf = work / "article.pdf"
        command = [str(binary), "article.yu", "-o", "article.pdf"]
        src.write_text(edit["article"]("same",0))
        subprocess.run(command, cwd=work, env=env, timeout=80, capture_output=True, check=True)
        image, = work.rglob("*.yuc")
        seed = image.read_bytes()
        for case in cases:
            src.write_text(edit["article"](case,0))
            pdf.unlink(missing_ok=True)
            log = work / (case+".cg")
            opts = (dict(env, YULANG_CACHE="off", YUAMI_CACHE="off") if case == "off" else env)
            with log.with_suffix(".log").open("wb") as out:
                subprocess.run(["valgrind", "--tool=callgrind", "--callgrind-out-file="+str(log)]
                               +command, cwd=work, env=opts, timeout=500, check=True, stderr=out)
            pages, digest = edit["verify"](pdf,case)
            assert digest == checked.setdefault(case,digest)
            ir = re.search(r"^summary: (\d+)",log.read_text(),re.MULTILINE).group(1)
            writer.writerow([name,case,ir,pages,digest,int(image.read_bytes()==seed)])
            sys.stdout.flush()
            image.write_bytes(seed)

if __name__ == "__main__":
    counts(Path(sys.argv[1]).resolve(),
           {k:Path(v).resolve() for k,v in (s.split("=",1) for s in sys.argv[3:])},
           sys.argv[2].split(","))
