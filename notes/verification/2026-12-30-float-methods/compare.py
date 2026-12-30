"""Check unmodified output or the complete final 64-bit payload including NaN."""
import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

def run(*cmd):
    p = subprocess.run(cmd,env=dict(os.environ,YUAMI_CACHE="off",YULANG_CACHE="off"),
                       capture_output=True,timeout=120)
    if p.returncode != 0:
        raise ValueError((str(cmd[0]),p.stderr[-480:]))
    return p.stdout

def check(mode, source, plain, jit, diff, wasm):
    assert mode in ("hex","decimal")
    print("group values sha256 invalid_results negative_zeros")
    for key in ["unary","binary","stats","local","tails"]:
        file = source/(key+".yu")
        expected = run(plain,file)
        lines = expected.splitlines()
        entries = list(csv.reader((source/(key+".csv")).open()))
        assert len(lines) == len(entries)
        if mode=="hex":
            assert all(re.fullmatch(b"[0-9a-f]{16}",x) for x in lines)
        results = {"jit":run(jit,file)}
        script = run(plain,"--print-roots",file)
        assert script.splitlines()[-1].startswith(b"run roots [")
        results["script"] = script[:script.rindex(b"run roots [")]
        if key in ("unary","binary"):
            results["registers/observed/script"]=run(diff,file)
        both = run("node","--stack-size=8192",Path(__file__).with_name("play.cjs"),wasm,file)
        results["wasm"]=both[:len(expected)]
        results["wasm_replay"]=both[len(expected):]
        for engine,result in results.items():
            if result != expected:
                differences = [(i,e,s,t) for i,(e,s,t) in
                               enumerate(zip(entries,lines,result.splitlines())) if s!=t]
                raise ValueError((key,engine,len(result),len(expected),len(differences),differences[:5]))
        print(key,len(lines),hashlib.sha256(expected).hexdigest(),
              lines.count(b"7ff8000000000000" if mode=="hex" else b"NaN"),
              lines.count(b"8000000000000000" if mode=="hex" else b"-0.0"),flush=True)

if __name__ == "__main__":
    check(sys.argv[1],*[Path(s).absolute() for s in sys.argv[2:]])
