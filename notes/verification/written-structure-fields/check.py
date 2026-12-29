#!/usr/bin/env python3
"""Check published type text, execution, and UTF-8 diagnostic ranges."""
import argparse
import json
import os
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("binary", type=Path)
parser.add_argument("--baseline", action="store_true", help="expect the original behavior")
parser.add_argument("--before", type=Path, help="also run a baseline executable")
parser.add_argument("--json", type=Path, help="save each observed result")
args = parser.parse_args()
cases = json.loads(Path(__file__).with_name("cases.json").read_text())


def verify(binary, baseline):
    rows = []
    for case in cases:
        source = "// 型 🦋\n" + case["source"]
        accepted = not case.get("missing") or (baseline and case.get("before") is not None)
        for flags in (["check", "--types-full"], ["run", "--print-roots"]):
            proc = subprocess.run(
                [str(binary.resolve()), *flags, "-"], input=source, text=True,
                capture_output=True, timeout=30, env={**os.environ, "YULANG_CACHE": "off"},
            )
            if accepted:
                types = case.get("types", case.get("before"))
                stdout = case.get("stdout", case.get("before_stdout"))
                expected = types if flags[0] == "check" else stdout + "run roots [()]\n"
                ok = (proc.returncode, proc.stdout, proc.stderr) == (0, expected, "")
            else:
                start = len(source.split(".missing", 1)[0].encode())
                line = f'<stdin>.yu:{start}..{start + len(".missing")}: Unknown("missing")'
                shape = "type shape `point` is not compatible with required shape `record {missing}`"
                if not baseline and flags[0] == "run":
                    # The established CLI run format for shape errors is compact.
                    expected = (
                        "compile error [yulang.lowering]: source has lowering errors\n"
                        f"  detail: {shape}\n"
                        "  hint: run `yuami check` to see source ranges before running\n"
                    )
                    ok = (proc.returncode, proc.stdout, proc.stderr) == (1, "", expected)
                else:
                    ok = proc.returncode == 1 and proc.stdout == "" and line in proc.stderr.splitlines()
                    if not baseline:
                        ok = ok and f"detail: {shape}" in proc.stderr.splitlines()
            rows.append(dict(name=case["name"], flags=flags, baseline=baseline, ok=ok,
                             status=proc.returncode, stdout=proc.stdout, stderr=proc.stderr))
    return rows


rows = verify(args.binary, args.baseline)
if args.before:
    rows += verify(args.before, True)
if args.json:
    args.json.write_text(json.dumps(rows, ensure_ascii=False, indent=2) + "\n")
bad = [row for row in rows if not row["ok"]]
if bad:
    raise SystemExit(json.dumps(bad, ensure_ascii=False, indent=2))
print(f"PASS {len(rows)} CLI observations")
