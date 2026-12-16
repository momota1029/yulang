#!/usr/bin/env python3
"""Run the two pinned Y2 source sets under the Y2 fixture contracts. See raw_runs.md."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import csv
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time
import tomllib

from check_types_census import git, type_flag
from demo import RUNTIME, expected_diagnostic, materialize
from inference_time.contract import Y2_REVISION as REVISION

MANIFEST = "tests/yulang/cases.toml"


def contracts():
    rows = {}
    for case in tomllib.loads(git("show", f"{REVISION}:{MANIFEST}").decode())["case"]:
        key = "tests/yulang/" + case.get("file", "")
        if key.startswith(RUNTIME + "/") and case["kind"] in ("run", "test"):
            if key in rows or "expect_stdout" not in case:
                raise ValueError(f"missing or duplicate output contract: {key}")
            rows[key] = case
    return rows


def verify(path, data):
    if path.is_symlink() or path.read_bytes() != data:
        raise ValueError(f"differs from {REVISION}: {path}")


def extract(root, corpus):
    """Use Git for the executable tree, including source-relative modules and data."""
    manifest = contracts()
    files, entries = {}, []
    tree = git("ls-tree", "-rz", REVISION, "--", RUNTIME, "examples")
    for entry in tree.decode().rstrip("\0").split("\0"):
        header, name = entry.split("\t", 1)
        mode, kind, oid = header.split()
        if (mode, kind) != ("100644", "blob"):
            raise ValueError(name)
        data = git("cat-file", "blob", oid)
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        files[path] = data
        if not name.endswith(".yu"):
            continue
        runtime = name.startswith(RUNTIME + "/")
        directory = RUNTIME if runtime else "examples"
        key = "main__" + directory.replace("/", "_") + name[len(directory):]
        # Verify the inputs of the earlier Y2 run independently. Migrated and
        # stripped entries can be present in this tree but cannot supply data.
        verify(corpus / key, data)
        case = manifest.pop(name) if runtime else {}
        for fixture in case.get("temp_files", []):
            if fixture["placeholder"].encode() not in data:
                raise ValueError(f"missing placeholder in raw {name}")
        entries.append((name, key, case))
    if manifest or Counter(bool(c) for _, _, c in entries) != {True: 128, False: 34}:
        raise ValueError("raw input set differs from the pinned 128 + 34")
    return files, entries


def references(path):
    rows = {}
    with path.open(encoding="utf-8") as source:
        for line in source:
            row = json.loads(line)
            key = row["file"]
            if key in rows:
                raise ValueError(f"duplicate Y2 reference: {key}")
            rows[key] = row
    return rows


def reference(case, old):
    status = old.get("status", "missing")
    output = old.get("out")
    if old and old["host"] != case.get("host", "native"):
        raise ValueError("Y2 host differs from the declared host")
    if status == "ok":
        if output is None:
            status = "missing"
        elif len(output) >= 2048:
            # inference_time/y2.py stores at most 2048 characters.
            status = "possibly_truncated"
    if case:
        return status, "cases.toml", case["expect_stdout"]
    if status == "ok":
        return status, "Y2 run", output
    return status, "", None


def invoke(binary, root, args, timeout):
    start = time.monotonic_ns()
    try:
        p = subprocess.run([binary, *args], cwd=root, timeout=timeout,
                           stdin=subprocess.DEVNULL, capture_output=True)
        rc, out, err = p.returncode, p.stdout, p.stderr
        status = "ok" if not rc else "crash" if rc < 0 or b"panicked" in err else "error"
    except subprocess.TimeoutExpired as e:
        status, rc, out, err = "timeout", None, e.stdout or b"", e.stderr or b""
    return dict(status=status, rc=rc, wall_ns=time.monotonic_ns() - start,
                out=out.decode(errors="surrogateescape"), err=err.decode(errors="surrogateescape"))


def score(case, result, expected):
    positive = case.get("expect_success", True)
    ok = result["status"] == "ok"
    complete = result["status"] in ("ok", "error")
    same = result["out"] == expected if complete and expected is not None else None
    diagnostic = None
    if not positive:
        diagnostic = expected_diagnostic(case, dict(status=result["status"], run=result["out"],
                                                    run_err=result["err"]))
    return dict(positive=positive, exit_zero=ok, normal=positive and ok,
                stdout_exact=same, matched=positive and ok and same is True,
                diagnostic_match=diagnostic)


@contextmanager
def execution_source(name, data, case, raw_placeholders):
    fixtures = case.get("temp_files", [])
    if not fixtures or raw_placeholders:
        yield name, data, []
        return

    # Y2 contract.rs materialize_contract_run_case. Keep the pristine tree and
    # every other case separate, including when two files use the same marker.
    with TemporaryDirectory(prefix=f"yulang-contract-{case['name']}-") as tmp:
        directory = Path(tmp).absolute()
        # demo.materialize uses JSON string escaping. The generated ASCII paths
        # must have the same quoting as Rust's Debug for str in contract.rs.
        if not str(directory).isascii() or not str(directory).isprintable():
            raise ValueError("use a printable ASCII TMPDIR for Y2 fixture paths")
        expanded = materialize(data.decode(), fixtures, directory).encode()
        entry = directory / "main.yu"
        entry.write_bytes(expanded)
        checks = [(directory / f"temp-{i}.txt", fixture)
                  for i, fixture in enumerate(fixtures) if "expect_contents" in fixture]
        yield str(entry), expanded, checks


def file_mismatches(checks):
    failures = []
    for path, fixture in checks:
        try:
            equal = path.is_file() and path.read_bytes() == fixture["expect_contents"].encode()
        except OSError:
            equal = False
        if not equal:
            failures.append(fixture["placeholder"])
    return failures


def measure(binary, root, entry, files, refs, timeout, raw_placeholders=False, type_option="--types-full"):
    name, key, case = entry
    host = case.get("host", "native")
    flags = ["run", "--host", host]
    if case.get("print_roots", True):
        flags.append("--print-roots")
    if case.get("kind") == "test":
        flags = ["test"]
    old = refs.get(key, {})
    status, source, expected = reference(case, old)
    data = files[root / name]
    verify(root / name, data)
    with execution_source(name, data, case, raw_placeholders) as (path, executed, checks):
        check = invoke(binary, root, ["check", type_option, path], timeout)
        verify(root / path, executed)
        result = invoke(binary, root, [*flags, path], timeout)
        verify(root / path, executed)
        failures = file_mismatches(checks)
    scores = score(case, result, expected)
    contract = None
    if case and not (raw_placeholders and case.get("temp_files")):
        output = scores["matched"] if scores["positive"] else scores["diagnostic_match"]
        contract = (output and not failures
                    and ("expect_stderr" not in case or result["err"] == case["expect_stderr"])
                    and all(s in result["err"] for s in case.get("expect_stderr_contains", [])))
    typed = check["status"] == "ok" and not any(
        line.rstrip().endswith("…") for line in check["out"].splitlines())
    return dict(group="runtime" if case else "examples", file=name, input_sha256=sha(data),
                executed_sha256=sha(executed), expanded=path != name,
                file_checks=len(checks), file_mismatches=json.dumps(failures),
                contract_match=contract,
                host=host, command=" ".join(flags), fixtures=len(case.get("temp_files", [])),
                y2_case=case.get("name"), y2_std=case.get("std"), y2_backend=case.get("backend"),
                native_clock=host == "native" and b"std::time::clock::now" in data,
                check=check["status"], typed=typed, check_ns=check["wall_ns"],
                types=json.dumps(check["out"]), check_stderr=json.dumps(check["err"]),
                run=result["status"], rc=result["rc"], wall_ns=result["wall_ns"],
                **scores, reference=source,
                expected_stdout=json.dumps(expected) if expected is not None else "",
                stdout=json.dumps(result["out"]), stderr=json.dumps(result["err"]),
                expected_stderr=json.dumps(case["expect_stderr"]) if "expect_stderr" in case else "",
                stderr_contains=json.dumps(case.get("expect_stderr_contains", [])),
                y2_status=status, y2_stdout=json.dumps(old["out"]) if "out" in old else "",
                y2_wall_ns=old.get("wall"), y2_timeout_s=old.get("timeout"))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def summary(rows):
    staged = any(r["expanded"] for r in rows)
    fixture_label = "runtime with Y2 fixtures" if staged else "runtime with raw placeholders"
    yield "| group | inputs | typed | exit 0 | normal | stdout match | diagnostic match | contract |"
    yield "|---|---:|---:|---:|---:|---:|---:|---:|"
    for label, group in (
        ("runtime", [r for r in rows if r["group"] == "runtime"]),
        ("runtime without fixtures", [r for r in rows if r["group"] == "runtime" and not r["fixtures"]]),
        (fixture_label, [r for r in rows if r["fixtures"]]),
        ("examples", [r for r in rows if r["group"] == "examples"]),
    ):
        counts = [len(group)] + [sum(bool(r[k]) for r in group)
                                 for k in ("typed", "exit_zero", "normal", "matched")]
        errors = [r for r in group if not r["positive"]]
        diagnostics = f"{sum(r['diagnostic_match'] for r in errors)}/{len(errors)}" if errors else "–"
        scored = [r["contract_match"] for r in group if r["contract_match"] is not None]
        passed = f"{sum(scored)}/{len(scored)}" if scored else "–"
        yield "| " + " | ".join(map(str, [label, *counts, diagnostics, passed])) + " |"
    checks = sum(r["file_checks"] for r in rows)
    failures = sum(len(json.loads(r["file_mismatches"])) for r in rows)
    if checks:
        yield ""
        yield f"Y2 expect_contents checks matched {checks - failures}/{checks}."
    examples = [r for r in rows if r["group"] == "examples"]
    yield ""
    yield ("Normal counts successful positive commands. Exact stdout also requires "
           "a reference. Negative commands are scored separately against both streams. "
           "Contract checks the exit status, specified streams and final file contents.")
    yield ""
    yield "Y2 examples " + ", ".join(f"{k} {n}" for k, n in sorted(
        Counter(r["y2_status"] for r in examples).items()))
    for row in examples:
        if row["native_clock"] or row["y2_status"] != "ok":
            reason = row["y2_status"] + (", native clock" if row["native_clock"] else "")
            yield f"- `{row['file']}` ({reason})"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    p.add_argument("--bin", required=True, type=Path)
    p.add_argument("--corpus", required=True, type=Path, help="original Y2 timing input tree")
    p.add_argument("--y2-jsonl", required=True, type=Path, help="inference_time/y2.py output")
    p.add_argument("--raw-placeholders", action="store_true",
                   help="compare with the previous run using literal temp_files markers")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--timeout", type=float, default=15)
    args = p.parse_args()
    binary = args.bin.resolve(strict=True)
    digest = sha(binary.read_bytes())
    flag = type_flag(binary)
    reference_digest = sha(args.y2_jsonl.read_bytes())
    refs = references(args.y2_jsonl)
    args.out.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        files, entries = extract(root, args.corpus)
        with ThreadPoolExecutor(args.jobs) as workers:
            rows = list(workers.map(
                lambda entry: measure(binary, root, entry, files, refs, args.timeout,
                                      args.raw_placeholders, flag), entries))
        for path, data in files.items():
            verify(path, data)
    if sha(binary.read_bytes()) != digest or sha(args.y2_jsonl.read_bytes()) != reference_digest:
        raise ValueError("CLI or reference data changed during the run")
    with (args.out / "raw.csv").open("w", newline="", encoding="utf-8") as output:
        writer = csv.DictWriter(output, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    lines = ["# Raw Y2 sources", "", f"Y2 `{REVISION}`", "",
             f"Y3 CLI SHA256 `{digest}`", "",
             f"Y2 JSONL SHA256 `{reference_digest}`", "",
             f"{args.jobs} workers, {args.timeout:g} s per command", "", *summary(rows)]
    print("\n".join(lines))
    (args.out / "summary.md").write_text("\n".join(lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
