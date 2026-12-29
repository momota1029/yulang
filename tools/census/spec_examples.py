#!/usr/bin/env python3
"""Exercise reviewed examples from the specification. See spec_examples.md."""
import argparse
from collections import Counter
from dataclasses import asdict
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from spec_blocks import blocks
from spec_cases import register

ROOT = Path(__file__).resolve().parents[2]
CHECK = ("check", "--types-full", "entry.yu")
LOCATION = re.compile(r"^(?!warning: )(?:.*[/\\])?entry\.yu:(\d+)\.\.(\d+): (.+)$", re.M)


def invoke(binary, directory, args, timeout):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("YULANG_", "YUAMI_"))}
    env.update(YULANG_CACHE="off", YULANG_OFFLINE="1", YULANG_LIB_DIR=str(directory / "lib"))
    p = subprocess.run([binary, *args], stdin=subprocess.DEVNULL, capture_output=True,
                       cwd=directory, env=env, timeout=timeout)
    out, err = p.stdout.decode(), p.stderr.decode()
    if p.returncode not in (0, 1) or "panicked at" in err or "stack overflow" in err:
        raise RuntimeError(f"{args}: exit {p.returncode}: {err}")
    result = dict(rc=p.returncode, out=out, err=err)
    if p.returncode:
        location = LOCATION.search(err)
        if location:
            start, end = map(int, location.groups()[:2])
            data = (directory / "entry.yu").read_bytes()
            if not 0 <= start <= end <= len(data):
                raise ValueError(f"bad diagnostic range: {location.group()}")
            result.update(cause=location[3], span=[start, end], at=data[start:end].decode())
        else:
            result["cause"] = err.splitlines()[0] if err else "missing diagnostic"
    return result


def write(root, path, source):
    file = root / path
    file.parent.mkdir(parents=True, exist_ok=True)
    file.write_bytes(source.encode())


def verdict(case, check, run=None):
    """A rejection must reach its intended cause. A gap never counts as a successful test."""
    failure = None
    if check["rc"]:
        cause = check["cause"]
        if (case.reject and (cause == case.reject or cause.startswith(case.reject + " ("))
                and (case.at is None or case.at == check.get("at", "").strip())):
            expected = case.expected_span()
            if expected is not None and check.get("span") != expected:
                failure = f"check: {cause}, expected bytes {expected}, got {check.get('span')}"
        else:
            failure = f"check: {cause} at {check.get('at')!r}"
    elif case.reject:
        failure = f"accepted, expected {case.reject}"
    elif missing := [t for t in case.types if t not in check["out"].splitlines()]:
        failure = f"types: missing {missing!r}, got {check['out']!r}"
    elif case.warning is not None and case.warning not in check["err"]:
        failure = f"warning: expected {case.warning!r}, got {check['err']!r}"
    elif case.action in ("run", "test") and run is None:
        failure = "missing execution result"
    elif run is not None:
        expected = case.stdout or ""
        if case.roots is not None:
            expected += f"run roots [{case.roots}]\n"
        if case.tests is not None:
            expected = f"test result: {case.tests} passed; 0 failed\n"
        if run["rc"]:
            failure = f"{case.action}: {run['cause']}"
        elif run["out"] != expected:
            failure = f"output: expected {expected!r}, got {run['out']!r}"
    if case.gap:
        if failure is None:
            return "changed", "previous gap closed; verify and remove its marker"
        if (check["rc"] == 1 and check["cause"] == case.gap.cause
                and check.get("at") == case.gap.at):
            return "gap", f"{case.gap.layer}: {failure}"
    return ("failed", failure) if failure else ("ok", "")


def exercise(binary, example, timeout):
    block = example.block
    record = dict(site=block.site, language=block.language, note=example.note,
                  original=block.raw, cases=[])
    with TemporaryDirectory(prefix="yu-spec-") as temp:
        raw = Path(temp) / "raw"
        write(raw, "entry.yu", block.raw)
        record["raw"] = invoke(binary, raw, CHECK, timeout)
        for i, case in enumerate(example.cases):
            project = Path(temp) / str(i)
            write(project, "entry.yu", case.source)
            for path, source in case.files.items():
                write(project, path, source)
            for library in case.install:
                reg = invoke(binary, project, ("realm", "install", library), timeout)
                if reg["rc"]:
                    raise ValueError(reg["err"])
            direct = case.source == block.raw and not case.files and not case.install
            check = record["raw"] if direct else invoke(binary, project, CHECK, timeout)
            run = None
            if not check["rc"] and not case.reject:
                if case.tests is not None:
                    run = invoke(binary, project, ("test", "entry.yu"), timeout)
                elif case.action == "run":
                    flags = ["--print-roots"] if case.roots is not None else []
                    run = invoke(binary, project, ("run", "--host", "mock-server",
                                                   *flags, "entry.yu"), timeout)
            status, detail = verdict(case, check, run)
            record["cases"].append(dict(action=case.action, direct=direct, status=status,
                                        detail=detail, check=check, run=run, **asdict(case)))
    return record


def programs(entries):
    """Include manuscript examples even where the fence is tagged text."""
    for b in entries:
        if b.language in ("yuami", "yulang", "yu", "yumark") or b.file == "yumark.md":
            yield b
        elif b.language not in ("text", "toml", ""):
            raise ValueError(f"{b.site}: unclassified language {b.language!r}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin", type=Path, default=ROOT / "target/debug/yuami")
    ap.add_argument("--json", type=Path, help="write raw diagnostics and individual outcomes")
    ap.add_argument("--chapter", help="limit execution to a filename prefix, e.g. 03c")
    ap.add_argument("--strict", action="store_true", help="also fail on known discrepancies")
    ap.add_argument("--timeout", type=int, default=30, help="per child, in seconds")
    args = ap.parse_args()
    binary = args.bin.resolve(strict=True)
    examples = register(programs(blocks(ROOT / "spec")))
    records = []
    failures = 0
    for example in examples:
        if args.chapter and not example.block.file.startswith(args.chapter):
            continue
        try:
            row = exercise(binary, example, args.timeout)
        except (RuntimeError, OSError, ValueError, subprocess.TimeoutExpired) as e:
            print(f"{example.block.site}: {e}", file=sys.stderr)
            failures += 1
            continue
        records.append(row)
        for i, case in enumerate(row["cases"], 1):
            if case["status"] != "ok":
                print(f"{row['site']}#{i} {case['status']}: {case['detail']}", flush=True)
                if case["status"] != "gap" or args.strict:
                    failures += 1
    if not records:
        ap.error("no matching examples completed")
    if args.json:
        args.json.write_text(json.dumps(records, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    checks = [c for row in records for c in row["cases"]]
    print(f"{len(records)} blocks, {sum(not r['raw']['rc'] for r in records)} raw checks passed,"
          f" {sum(not r['cases'] for r in records)} excerpts without a standalone contract")
    print(f"{len(checks)} cases: {dict(Counter(c['status'] for c in checks))}")
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
