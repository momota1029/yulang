#!/usr/bin/env python3
"""Verify type checking, evaluation and byte ranges at the CLI boundary."""
import argparse
import json
import os
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("binary", type=Path)
parser.add_argument("--before", type=Path, help="also verify the original behavior")
parser.add_argument("--baseline", action="store_true", help="expect old behavior from the given binary")
parser.add_argument("--json", type=Path, help="write each observed stdout, error and exit code")
args = parser.parse_args()
cases = json.loads(Path(__file__).with_name("cases.json").read_text())


def verify(binary, baseline):
    rows = []
    for case in cases:
        marked = "// 型 🦋\n" + case["source"]
        source = marked.replace("«", "").replace("»", "")
        expected = case.get("stdout", case.get("before") if baseline else None)
        for flags in (["check", "--types-full"], ["run", "--print-roots"]):
            proc = subprocess.run(
                [str(binary.resolve()), *flags, "-"], input=source, text=True,
                capture_output=True, timeout=30, env={**os.environ, "YULANG_CACHE": "off"},
            )
            if expected is None:
                start = len(marked.split("«")[0].encode())
                end = start + len(marked.split("«")[1].split("»")[0].encode())
                want = (1, "", f'<stdin>.yu:{start}..{end}: Duplicate("x")\n')
            else:
                want = (0, "" if flags[0] == "check" else expected + "\nrun roots [()]\n", "")
            got = (proc.returncode, proc.stdout, proc.stderr)
            rows.append(dict(name=case["name"], flags=flags, baseline=baseline,
                             rc=got[0], stdout=got[1], stderr=got[2], ok=got == want))
    return rows


rows = verify(args.binary, args.baseline)
if args.before:
    rows += verify(args.before, True)
if args.json:
    args.json.write_text(json.dumps(rows, ensure_ascii=False, indent=2) + "\n")
failures = [row for row in rows if not row["ok"]]
if failures:
    raise SystemExit(json.dumps(failures, ensure_ascii=False, indent=2))
print(f"PASS {len(rows)} CLI observations")
