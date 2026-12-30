"""Compare all method and reduction results across CLI and Playground."""
from pathlib import Path
import hashlib
import os
import subprocess
import sys

def load(args):
    return subprocess.run(args,capture_output=True,check=True,timeout=360,
        env=dict(os.environ,YUAMI_CACHE="off",YULANG_CACHE="off"))

def check(mode, inputs, first, jit, fast, native, wasm):
    assert mode in ["decimal","hex"]
    print("case values sha256 plain_grouped jit_grouped native_steps")
    for name, lines, n in [("points",26,520),("reduce",6,1)]:
        path=inputs/(name+".yu")
        output=load([first,path]).stdout
        batch=output.splitlines()
        assert len(batch)==lines
        cells=[line.strip(b"[]").split(b", ") for line in batch]
        assert all(len(row)==n for row in cells)
        if mode=="hex":
            assert all(len(x)==16 and int(x,16)>=0 for row in cells for x in row)
        plain=load([fast,path])
        compiled=load([native,path])
        script=load([first,"--print-roots",path]).stdout
        assert script.splitlines()[-1].startswith(b"run roots [")
        assert output==script[:script.rindex(b"run roots [")]
        assert output==plain.stdout==compiled.stdout==load([jit,path]).stdout
        js=Path(__file__).parents[1]/"2026-12-30-float-methods/play.cjs"
        assert output*2==load(["node","--stack-size=8192",js,wasm,path]).stdout
        a,_=map(int,plain.stderr.split())
        b,c=map(int,compiled.stderr.split())
        print(name,n*lines,hashlib.sha256(output).hexdigest(),a,b,c,flush=True)

if __name__=="__main__":
    check(sys.argv[1],*[Path(s).absolute() for s in sys.argv[2:]])
