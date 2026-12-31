"""Check that cross-band visibility does not erase a hidden sibling's effect row."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile


FAMILY = """pub act box:
    pub get: () -> int
    our peek: () -> int
pub settle(f: () -> [box] _) = catch f():
    box::get(), k -> 3
    box::peek(), k -> 4
"""
SOURCE = """use realm/ops::box as q
use realm/ops::settle
my only(f: () -> [q] _) = catch f(): q::get(), k -> 1
my read() = q::get()
our hit() = only read
our direct() = catch read(): q::get(), k -> 5
our result() = settle hit
say: result()
"""
TYPES = "hit: () -> [box] int\ndirect: () -> int\nresult: () -> int\n"


def cases():
    yield "public callback with hidden sibling", SOURCE, None
    yield "incorrect purity", SOURCE.replace(
        "our hit() = only read", "our hit(): [] int = only read"
    ), "InconsistentTypes"
    yield "hidden sibling arm", SOURCE.replace(
        "my only(f: () -> [q] _) = catch f(): q::get(), k -> 1",
        "my only(f: () -> [q] _) = catch f():\n    q::get(), k -> 1\n    q::peek(), k -> 2",
    ), 'Unknown("peek")'
    yield "direct hidden operation", SOURCE.replace(
        "say: result()", "say: q::peek()"
    ), 'Unknown("peek")'


def execute(exe, source):
    with tempfile.TemporaryDirectory(prefix="yu-parent-coverage-") as tmp:
        root = Path(tmp)
        (root / "ops.yu").write_text(FAMILY)
        (root / "main.yu").write_text(source)
        env = {
            **os.environ,
            "HOME": str(root / "home"),
            "YULANG_LIB_DIR": str(root / "lib"),
            "XDG_CACHE_HOME": str(root / "cache"),
            "YULANG_CACHE": "off",
        }
        rows = []
        for args in (["check", "--types-full", "main.yu"], ["run", "main.yu"]):
            p = subprocess.run([str(exe), *args], cwd=root, env=env,
                               text=True, capture_output=True, timeout=60)
            rows.append({"rc": p.returncode, "out": p.stdout,
                         "err": p.stderr.replace(str(root), "<root>")})
        return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    args = parser.parse_args()
    failed = []
    for name, source, diagnostic in cases():
        rows = execute(args.executable.resolve(), source)
        if diagnostic is None:
            ok = (rows[0] == {"rc": 0, "out": TYPES, "err": ""}
                  and rows[1] == {"rc": 0, "out": "1\n", "err": ""})
        else:
            ok = all(row["rc"] == 1 and diagnostic in row["err"] and not row["out"]
                     for row in rows)
        print(json.dumps({"name": name, "rows": rows, "ok": ok}, ensure_ascii=False))
        if not ok:
            failed.append(name)
    print("failures:", failed)
    return int(bool(failed))


if __name__ == "__main__":
    raise SystemExit(main())
