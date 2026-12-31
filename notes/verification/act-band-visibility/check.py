#!/usr/bin/env python3
"""Exercise the lexical band boundary of authored effects in the ordinary CLI.

Pass a checked release yulang executable and optionally the pre-fix executable
as --before. Effect IDs, operation visibility and handler scope are read through
the same source files, not by interpreting the compiler's internal tables.
The expected failures are lexical; no effects or output should escape them.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile


def family(visibility="pub", operation="pub", *, alias=False, wrapper=False):
    source = f"{visibility} act ask:\n    {operation} get: () -> int\n"
    if alias:
        source += "pub use ask as exposed\n"
    if wrapper:
        source += "pub number()=catch ask::get()+1:\n    ask::get(), k -> k 3\n"
    return source


def call(path):
    return f"use {path} as q\nsay: catch q::get()+1:\n    q::get(), k -> k 3\n"


def cases():
    for name, visibility, operation, alias, expected in (
        ("direct public", "pub", "pub", False, "4\n"),
        ("direct hidden member", "pub", "our", False, 'Unknown("get")'),
        ("direct internal family", "our", "pub", False, 'Unknown("ask")'),
        ("public family alias", "pub", "pub", True, "4\n"),
        ("alias hidden member", "pub", "our", True, 'Unknown("get")'),
        ("internal family public alias", "our", "pub", True, "4\n"),
        ("internal alias hidden member", "our", "our", True, 'Unknown("get")'),
    ):
        path = "realm/ops::" + ("exposed" if alias else "ask")
        yield name, {
            "ops.yu": family(visibility, operation, alias=alias),
            "main.yu": call(path),
        }, expected
    for operation in ("pub", "our"):
        yield f"same band {operation}", {
            "ops.yu": family("our", operation),
            "main.yu": "mod ops;\n" + call("ops::ask"),
        }, "4\n"
        yield f"wrapper {operation}", {
            "ops.yu": family("pub", operation, wrapper=True),
            "main.yu": "use realm/ops::number\nsay: number()\n",
        }, "4\n"
    yield "unimported entry family", {
        "ops.yu": "pub f()=catch ask::get()+1:\n    ask::get(), k -> k 3\n",
        "main.yu": "pub act ask:\n    pub get: () -> int\n"
        "use realm/ops::f\nsay: f()\n",
    }, 'Unknown("ask")'
    blocked = (
        "pub act blocked:\n    pub get: () -> int\n"
        "    our run(x: [_] _) = catch x:\n        blocked::get(), k -> k 4\n"
        "pub use blocked as exposed\n"
    )
    opened = (
        "pub act opened:\n    pub get: () -> int\n"
        "    pub run(x: [_] _) = catch x:\n        opened::get(), k -> k 5\n"
        "pub use opened as exposed\n"
    )
    yield "the public method forwards the other effect", {
        "blocked.yu": blocked,
        "open.yu": opened,
        "main.yu": "use realm/blocked::exposed as a\n"
        "use realm/open::exposed as b\n"
        "say: catch (a::get() + b::get()).run:\n    a::get(), k -> k 2\n",
    }, "7\n"
    yield "a field sharing the hidden method name", {
        "blocked.yu": blocked,
        "main.yu": "use realm/blocked::exposed as a\n"
        "my item={run:7,}\nsay: item.run\n",
    }, "7\n"
    yield "a role sharing the hidden method name", {
        "blocked.yu": blocked,
        "main.yu": "use realm/blocked::exposed as a\n"
        "role Runner 'a:\n    our a.run: int\n"
        "impl int: Runner:\n    our x.run = x+1\nsay: (7).run\n",
    }, "8\n"


def execute(exe, files):
    with tempfile.TemporaryDirectory(prefix="yu-band-effects-") as tmp:
        root = Path(tmp)
        env = {
            **os.environ,
            "YULANG_CACHE": "off",
            "HOME": str(root / "home"),
            "YULANG_LIB_DIR": str(root / "lib"),
            "XDG_CACHE_HOME": str(root / "cache"),
        }
        for file, source in files.items():
            (root / file).write_text(source)
        rows = []
        for cmd in (["check", "--types-full", "main.yu"], ["run", "main.yu"]):
            p = subprocess.run(
                [str(exe), *cmd], cwd=root, env=env,
                text=True, capture_output=True, timeout=40,
            )
            rows.append({
                "rc": p.returncode,
                "out": p.stdout,
                "err": p.stderr.replace(str(root), "<root>"),
            })
        return rows


def passes(observed, expected):
    if expected.startswith("Unknown("):
        return all(row["rc"] == 1 and expected in row["err"] and not row["out"]
                   for row in observed)
    return (all(row["rc"] == 0 and not row["err"] for row in observed)
            and observed[1]["out"] == expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--before", type=Path)
    args = parser.parse_args()
    failures = []
    for name, files, expected in cases():
        got = execute(args.executable.resolve(), files)
        ok = passes(got, expected)
        record = dict(name=name, expected=expected, candidate=got, ok=ok)
        if args.before is not None:
            before = execute(args.before.resolve(), files)
            record.update(before=before, before_ok=passes(before, expected))
        print(json.dumps(record, ensure_ascii=False))
        if not ok:
            failures.append(name)
    print("failures:", failures)
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())
