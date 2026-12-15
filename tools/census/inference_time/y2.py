"""Native Y2 timings on the frozen sources (or materialized contracts).

Use the unmodified Y2 CLI with the full standard library. Keep a process per
entry to bound divergent/invalid examples. The CLI phase clock for poly
includes lowering and artifact work. A control hit is not an inference.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import time
import sys
from concurrent.futures import ThreadPoolExecutor


def parse(text):
    result = {}
    for key, value, unit in re.findall(
            r"^  run\.(build_poly|vm_eval|runtime_execute|root_format|total): ([\d.]+)(us|ms|s)$",
            text, re.M):
        result[key] = round(float(value) * {"us": 1000, "ms": 10**6, "s": 10**9}[unit])
    route = re.search(r"^  run.cache: (.*)$", text, re.M)
    if route:
        result["route"] = route[1]
        if not result.get("build_poly"):
            result.pop("build_poly", None)
    return result


def run(binary, std, file, timeout, cache, flags=()):
    start = time.monotonic_ns()
    try:
        result = subprocess.run([binary, "--std-root", std, "--runtime-phase-timings",
                                 "run", *flags, "--print-roots", file],
                                env=dict(os.environ, YULANG_CACHE_DIR=str(cache)),
                                timeout=timeout, text=True, errors="replace", capture_output=True)
    except subprocess.TimeoutExpired:
        return {"status": "timeout", "timeout": timeout}
    wall = time.monotonic_ns() - start
    stats = parse(result.stderr)
    return dict(stats, status="ok" if result.returncode == 0 else "error",
                wall=wall, out=result.stdout[:2048],
                error=result.stderr.split("runtime timing:")[0].strip()[:400])


def main():
    from contract import Y2_REVISION, hosts
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("corpus", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--y2", required=True, type=Path)
    p.add_argument("--full", type=Path, required=True, help="Y2 lib directory")
    p.add_argument("--revision", default=Y2_REVISION)
    p.add_argument("--cache", type=Path, required=True)
    p.add_argument("--fixtures", action="store_true",
                   help="measure Y2 runtime contracts with temp_files in a new directory")
    p.add_argument("--jobs", type=int, default=3)
    args = p.parse_args()
    root = args.corpus.resolve()
    if args.fixtures:
        sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
        from demo import collect
        root.mkdir(parents=True)
        files = [file for origin, file, _, _ in collect(root, args.revision, use_ports=False)
                 if origin == "fixture"]
    else:
        files = sorted(root.rglob("*.yu"))
    providers = hosts(args.revision)
    args.cache.mkdir(exist_ok=True, parents=True)
    seed = args.cache.resolve() / "prime.yu"
    seed.write_text("1\n")
    first = run(args.y2, args.full, seed, 720, args.cache)
    if first["status"] != "ok":
        raise RuntimeError(first)

    def measure(file):
        key = str(file.relative_to(root))
        if args.fixtures:
            key = f"main__tests_yulang_regressions_runtime/{file.name}"
        host = providers.get(key, "native")
        flags = ["--host", host] if host != "native" else []
        result = run(args.y2, args.full, file, 8, args.cache, flags)
        return dict(file=key, host=host, **result)

    with args.out.open("w") as f, ThreadPoolExecutor(args.jobs) as workers:
        for row in workers.map(measure, files):
            print(json.dumps(row, ensure_ascii=False), file=f, flush=True)


if __name__ == "__main__":
    main()
