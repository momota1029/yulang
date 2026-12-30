"""Check the fitted coefficients and residuals before changing test expectations."""
import csv
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
env = dict(os.environ,YULANG_CACHE="off",YUAMI_CACHE="off",OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1")

def read(*cmd):
    out = subprocess.check_output(cmd,text=True,env=env)
    xs = [float(s) for s in out.splitlines()]
    assert len(xs) == 14
    return xs

orig, new = [read(exe,root/"procrustes.yu") for exe in sys.argv[1:]]
expected = read("Rscript","--vanilla",root/"procrustes.R")
assert orig == expected, (orig, expected)
terms = ["scale","correlation","disparity","rmse","grid-scale","grid-rmse"]
terms += [f"grid-{i//2}-{i%2}" for i in range(8)]
writer=csv.writer(sys.stdout,lineterminator="\n")
writer.writerow(["value","previous","current","R","abs_difference"])
for term,x,y,z in zip(terms,orig,new,expected):
    assert abs(y-z)<=2**-51,(term,y,z)
    writer.writerow([term,x,y,z,abs(y-z)])
