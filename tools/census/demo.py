#!/usr/bin/env python3
"""Demo gate. Keep the frozen raw census separate (check_types_census.py).

One entry per Y2 runtime source. Use the matching Y3 migration when present
and expand the original contract's temp_files before invoking the CLI.
The playground gate additionally executes every example.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tomllib

from check_types_census import REPO, git, run_one
from inference_time.runtime import repeated

RUNTIME = "tests/yulang/regressions/runtime"


def materialize(source, fixtures, directory):
    # main:crates/yulang/src/contract.rs, materialize_contract_run_case
    for i, fixture in enumerate(fixtures):
        marker = fixture["placeholder"]
        if source is not None and marker not in source:
            raise ValueError(f"{directory}: missing placeholder {marker}")
        directory.mkdir(parents=True, exist_ok=True)
        folder = fixture.get("directory", False)
        path = directory / (f"temp-{i}.dir" if folder else f"temp-{i}.txt")
        if folder:
            path.mkdir(exist_ok=True)
        elif "contents" in fixture:
            path.write_text(fixture["contents"])
        elif not fixture.get("missing") or path.exists():
            raise ValueError(f"expected absent fixture {path}")
        literal = json.dumps(str(path), ensure_ascii=False)
        if not fixture.get("as_str"):
            literal = f"(std::text::path::of_bytes (std::text::str::to_bytes {literal}))"
        if source is not None:
            source = source.replace(marker, literal)
    return source


def collect(out, revision, use_ports=True):
    cases = tomllib.loads(git("show", f"{revision}:tests/yulang/cases.toml").decode())["case"]
    contracts = {}
    for case in cases:
        if "file" not in case:
            continue
        key = "tests/yulang/" + case["file"]
        if case["kind"] == "run" or key not in contracts:
            contracts[key] = case
    for file in sorted((Path(REPO) / "web/playground/examples").glob("*.yu")):
        yield "playground", file, file.name, {}
    files = git("ls-tree", "-rz", "--name-only", revision, "--", RUNTIME).decode().split("\0")
    for file in sorted(f for f in files if f.endswith(".yu")):
        name = Path(file).relative_to(RUNTIME)
        port = Path(REPO) / file
        contract = contracts[file]
        items = contract.get("temp_files", [])
        if use_ports and port.is_file():
            origin, source = "port", port.read_text()
        else:
            origin = "fixture" if items else "original"
            source = git("show", f"{revision}:{file}").decode()
        path = out / "runtime" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(materialize(source, items, out / "fixtures" / name))
        yield origin, path, str(name), contract


def expected_diagnostic(case, result):
    """Conservative Y2 contract match. Unsupported syntax never counts."""
    if result["status"] not in ("error", "run_error"):
        return False
    message = result.get("run_err", result.get("err", ""))
    if "expect_stderr" in case:
        return bool(case["expect_stderr"]) and message == case["expect_stderr"]
    parts = case.get("expect_stderr_contains", [])
    return bool(parts) and all(part in message for part in parts)


def passed(result):
    return result["positive"] and result["status"] == "ok"


def check(binary, probe, entry):
    origin, path, name, case = entry
    data = run_one(binary, str(path), {str(path)})
    if data["status"] == "ok" and "…" in data["out"]:
        data["status"] = "ok_ellipsis"
    host = case.get("host", "native")
    # The Y3 rollback migration runs and observes the restored value.
    positive = case.get("expect_success", True)
    migrated = origin == "port" and name == "file_mock_text_with_rollback_on_error.yu"
    data.update(host=host, positive=positive or migrated, y2_positive=positive,
                kind=case.get("kind", "run"), typed=data["status"] == "ok")
    # A negative run contract checks the run CLI even when check --types
    # already rejected the source. The two commands have different renderers.
    rejected_run = (not data["positive"] and data["kind"] == "run"
                    and data["status"] == "error")
    if data["typed"] or rejected_run:
        flags = ["run", "--host", host]
        if case.get("print_roots", True):
            flags.append("--print-roots")
        if data["kind"] == "test":
            flags = ["test"]
        if host == "mock-server":
            data.update(status="unsupported_host", cause=host)
        else:
            items = case.get("temp_files", [])
            directory = path.parents[1] / "fixtures" / name
            try:
                p = subprocess.run([binary, *flags, path], timeout=10,
                                   text=True, capture_output=True)
                data.update(run=p.stdout, run_err=p.stderr, run_rc=p.returncode)
                if rejected_run:
                    if not p.returncode:
                        data.update(status="unexpected_success", cause="run accepted rejected source")
                    data["diagnostic_exact"] = expected_diagnostic(case, data)
                    return dict(data, origin=origin, name=name)
                if p.returncode:
                    data.update(status="run_error", cause=p.stderr.strip())
                if "expect_stdout" in case:
                    data["stdout_exact"] = p.stdout == case["expect_stdout"]
                for i, fixture in enumerate(items):
                    if "expect_contents" in fixture:
                        target = directory / f"temp-{i}.txt"
                        if not target.is_file() or target.read_text() != fixture["expect_contents"]:
                            data.update(status="file_mismatch", cause=fixture["placeholder"])
                if probe and data["kind"] == "run":
                    def reset():
                        materialize(None, items, directory)
                    sample = repeated(probe, path, host, 3, reset)
                    if sample.get("stats"):
                        data["infer_ns"] = sum(sample["stats"]["ns"][1:5])
                    data["run_ns"] = sample.get("run_ns")
                    if (sample["status"] == "ok") != (p.returncode == 0):
                        data.update(status="probe_mismatch", cause=sample["status"])
            except subprocess.TimeoutExpired:
                data.update(status="timeout", cause="execution timeout")
    if not data["positive"]:
        data["diagnostic_exact"] = expected_diagnostic(case, data)
    return dict(data, origin=origin, name=name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--bin", default=str(Path(REPO) / "target/debug/yulang"))
    parser.add_argument("--probe", help="optional Y3 runtime probe for timing")
    parser.add_argument("--revision", default="main")
    args = parser.parse_args()
    revision = git("rev-parse", args.revision).decode().strip()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    entries = list(collect(out, revision))
    with ThreadPoolExecutor(6) as workers:
        results = list(workers.map(lambda e: check(args.bin, args.probe, e), entries))
    (out / "results.json").write_text(json.dumps(results, ensure_ascii=False, indent=1))
    total = Counter(r["origin"] for r in results)
    ok = Counter(r["origin"] for r in results if passed(r))
    typed = sum(r["typed"] for r in results if r["origin"] != "playground")
    count = sum(total.values()) - total["playground"]
    successes = sum(ok.values()) - ok["playground"]
    negatives = [r for r in results if not r["positive"]]
    matched = sum(r["diagnostic_exact"] for r in negatives)
    lines = [f"Playground {ok['playground']}/{total['playground']} · runtime typed {typed}/{count}, executed {successes}/{count}",
             f"Y2 diagnostic matches {matched}/{len(negatives)}",
             "", f"Y2 `{revision}`", ""]
    lines.extend(f"- {key} {ok[key]}/{total[key]}" for key in ("original", "fixture", "port"))
    print("\n".join(lines))
    lines.extend(["", "| file | source | result |", "|---|---|---|"])
    for r in results:
        cause = r["cause"].replace("|", "\\|").replace("\n", " ")
        status = r["status"]
        detail = "" if cause == status else f" · {cause}"
        lines.append(f"| {r['name']} | {r['origin']} | {status}{detail} |")
    (out / "summary.md").write_text("\n".join(lines) + "\n")
    if not (ok["playground"] == total["playground"] == 11 and count == 128 and successes * 10 > count * 7):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
