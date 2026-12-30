"""Compare all history values, including each interior point and the sign of zero."""
from pathlib import Path
import hashlib
import os
import subprocess
import sys

def run(cmd):
    return subprocess.run(cmd, capture_output=True, check=True, timeout=360,
                          env=dict(os.environ,YUAMI_CACHE="off",YULANG_CACHE="off")).stdout

def check(inputs, before, *after):
    total=0
    assert after
    print("input lists values sha256")
    for i in range(9):
        path=inputs/f"sample-{i}.yu"
        wanted=run([before,path])
        for exe in after:
            got=run([exe,path])
            assert got==wanted, path
        script=run([after[0],"--print-roots",path])
        assert script.splitlines()[-1].startswith(b"run roots [")
        assert script[:script.rindex(b"run roots [")]==wanted
        rows=wanted.splitlines()
        assert len(rows)==14 and rows[0]==b"[]"
        count=sum(len(r.strip(b"[]").split(b", ")) for r in rows[1:])
        print(path.name,len(rows),count,hashlib.sha256(wanted).hexdigest(),flush=True)
        total+=count
    assert total==8937

if __name__=="__main__":
    check(*(Path(p).absolute() for p in sys.argv[1:]))
