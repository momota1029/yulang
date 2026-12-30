"""Measure two builds on changed clients of the same installed library."""
import argparse
import os
from pathlib import Path
import statistics
import subprocess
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


def calls(i):
    yield f"pub twice{i} x = wrap{i} (wrap{i} x)"
    yield f"pub wrap{i} x = inc{i} x"
    yield f"pub inc{i} x = x+{i+1}"
    if i % 2 == 0:
        yield f"pub wide{i} (x:float) = inc{i} x"
    else:
        yield f"pub pair{i} x = (x,x)"


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--calls", action="store_true")
parser.add_argument("before", type=Path)
parser.add_argument("after", type=Path)
args = parser.parse_args()
before, after = args.before.resolve(), args.after.resolve()
make_group = calls if args.calls else group
exports = (
    ("twice0", "wrap0", "wide0", "pair1")
    if args.calls else ("wrap0", "times0", "square0", "pair1")
)
observations = ", ".join(f"{f} x" for f in exports)

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    lib = root / "cost"
    lib.mkdir()
    (lib / "realm.toml").write_text('[realm]\nname="cost"\nversion="1.0.0"\n')
    (lib / "main.yu").write_text(
        "pub mod child;\npub use child::{" + ", ".join(exports) + "}\n"
    )
    (lib / "child.yu").write_text(
        "".join(line + "\n" for i in range(128) for line in make_group(i))
    )
    env = dict(os.environ, YUAMI_OFFLINE="1", YUAMI_LIB_DIR=str(root / "lib"),
               YUAMI_CACHE="on", HOME=tmp)
    subprocess.run([after, "realm", "install", "cost"], cwd=root,
                   env=dict(env, YUAMI_CACHE="off"), check=True, timeout=45)
    records = {}
    samples = {"before": [], "after": []}
    order = [("before", before), ("after", after)]
    for i in range(4):
        entry = root / f"input{i}.yu"
        entry.write_text(
            "use local/cost/main::*\n"
            f"my combine x = ({observations})\n"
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
                for path, marker in records.items():
                    assert path.stat().st_mtime_ns == marker
            elif name == "before" and not args.calls:
                assert not list((root / name).rglob("*.yuf"))
            else:
                record, = (root / name).rglob("*.yuf")
                os.utime(record, (1000000000, 1000000000))
                records[record] = record.stat().st_mtime_ns
                print(name, "record bytes", record.stat().st_size)
        order.reverse()
    for name, values in samples.items():
        print(name, values, "median", statistics.median(values))
