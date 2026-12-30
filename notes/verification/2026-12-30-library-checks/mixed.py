"""Measure two builds on changed clients of the same installed library."""
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time


def group(i):
    yield f"pub inc{i} (x:int) = x+{i+1}"
    yield f"pub times{i} x = x*{i+2}"
    yield f"pub square{i}(x:float) = x*x"
    if i % 2 == 0:
        yield f"pub wrap{i} x = inc{i} x"
    else:
        yield f"pub pair{i} x = (x,x)"


before, after = (Path(arg).resolve() for arg in sys.argv[1:])
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    lib = root / "cost"
    lib.mkdir()
    (lib / "realm.toml").write_text('[realm]\nname="cost"\nversion="1.0.0"\n')
    (lib / "main.yu").write_text(
        "pub mod child;\npub use child::{wrap0, times0, square0, pair1}\n"
    )
    (lib / "child.yu").write_text(
        "".join(line + "\n" for i in range(128) for line in group(i))
    )
    env = dict(os.environ, YUAMI_OFFLINE="1", YUAMI_LIB_DIR=str(root / "lib"),
               YUAMI_CACHE="on", HOME=tmp)
    subprocess.run([after, "realm", "install", "cost"], cwd=root,
                   env=dict(env, YUAMI_CACHE="off"), check=True, timeout=45)
    samples = {"before": [], "after": []}
    order = [("before", before), ("after", after)]
    for i in range(4):
        entry = root / f"input{i}.yu"
        entry.write_text(
            "use local/cost/main::*\n"
            "my combine x = (wrap0 x, times0 x, square0 x, pair1 x)\n"
            f"my result = combine {7+i}\nsay result\n"
        )
        for name, compiler in order:
            start = time.perf_counter()
            out = subprocess.run([compiler, "check", entry], cwd=root,
                                 env=dict(env, XDG_CACHE_HOME=str(root / name)),
                                 capture_output=True, timeout=45)
            ms = (time.perf_counter() - start) * 1000
            assert out.returncode == 0 and not out.stderr and not out.stdout, out
            if i:
                samples[name].append(ms)
                assert record.stat().st_mtime_ns == marker
        if i == 0:
            assert not list((root / "before").rglob("*.yuf"))
            record, = (root / "after").rglob("*.yuf")
            os.utime(record, (1000000000, 1000000000))
            marker = record.stat().st_mtime_ns
            print("record bytes", record.stat().st_size)
        order.reverse()
    for name, values in samples.items():
        print(name, values, "median", statistics.median(values))
