"""Compare fresh solves with locally checked interfaces on changed clients."""
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

compiler = Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    lib = root / "cost"
    lib.mkdir()
    (lib / "realm.toml").write_text('[realm]\nname="cost"\nversion="1.0.0"\n')
    (lib / "main.yu").write_text("pub mod child;\npub use child::f0\n")
    (lib / "child.yu").write_text(
        "".join(f"pub f{i} (x:int) = x+{i+1}\n" for i in range(512))
    )
    env = dict(os.environ, YUAMI_OFFLINE="1", YUAMI_LIB_DIR=str(root / "lib"),
               XDG_CACHE_HOME=str(root / "cache"), HOME=tmp)
    subprocess.run([compiler, "realm", "install", "cost"], cwd=root, env=env,
                   check=True, timeout=45)
    samples = {"on": [], "off": []}
    for i in range(4):
        entry = root / f"input{i}.yu"
        entry.write_text(f"use local/cost/main::f0\nsay: f0 {7+i}\n")
        for mode in (("off", "on") if i % 2 == 0 else ("on", "off")):
            start = time.perf_counter()
            out = subprocess.run([compiler, "check", entry], cwd=root,
                                 env=dict(env, YUAMI_CACHE=mode),
                                 capture_output=True, timeout=45)
            ms = (time.perf_counter() - start) * 1000
            assert out.returncode == 0 and not out.stderr and not out.stdout, out
            if i:
                samples[mode].append(ms)
                assert record.stat().st_mtime_ns == marker
        if i == 0:
            record, = root.rglob("*.yuf")
            os.utime(record, (1000000000, 1000000000))
            marker = record.stat().st_mtime_ns
            print("record bytes", record.stat().st_size)
    for mode, values in samples.items():
        print(mode, values, "median", statistics.median(values))
