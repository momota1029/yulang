"""Differential CLI checks. Run against uninstrumented binaries."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

before, after = sys.argv[1:]
env = dict(os.environ, YUAMI_CACHE="off")
sources = [
    ('direct', 'pub f (s:str) = ((s.trim.split ",").join " ").trim\nsay: f " a,b "', 0),
    ('partial', 'pub f (s:str) = s.trim.split\nsay: f " a,b " ","', 0),
    ('multiple', 'pub f (s:str) = (s.replace_once "c" "a").trim.len\nsay: f " c "', 0),
    ('float', 'pub f (x:float) = (x.sqrt.pow 2.0).sqrt\nsay: f 16.0', 0),
    ('record', 'pub f t = t.trim.trim\nsay: f {trim:{trim:7,},}', 0),
    ('peers', 'pub f (s:str) = (s.trim.trim,(s.split ",").join "-")\nsay: f " a,b "', 0),
    ('map', 'pub f (s:str) = ((s.split ",").map (\\x -> x.trim)).join " "\nsay: f " a,b "', 0),
    ('mixed', 'pub keep x = x\nsay: ((keep {n:1}).n, keep 3, keep 4, keep "a")', 0),
    ('invalid', 'pub f (s:str) = (((s.split ",").join "-").split "-").join 1', 1),
    ('upper', 'pub f (s:str):int = ((s.trim.split ",").join "-").trim', 1),
    ('wrong_item', 'pub f (s:str) = ((s.split ",").map (\\x -> 1)).join "-"', 1),
    ('unknown', 'pub f (s:str) = (s.split ",").no_such_method\nsay: f "a,b"', 1),
]

with TemporaryDirectory() as tmp:
    for name, text, expected in sources:
        path = Path(tmp) / (name + '.yu')
        path.write_text(text + "\n", encoding="utf-8")
        for args in (["check", "--types"], ["run"]):
            def invoke(cli):
                p = subprocess.run([cli, *args, path], env=env, capture_output=True, timeout=30)
                return p.returncode, p.stdout, p.stderr

            left, right = invoke(before), invoke(after)
            if left != right or left[0] != expected:
                raise RuntimeError(name, args, left, right)
            print(*args, name, expected, len(left[1]), len(left[2]), flush=True)
