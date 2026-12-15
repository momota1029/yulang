"""Measure the isolated Y3 execution phase and retain the exact outcome."""
import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess


def sample(binary, file, host):
    try:
        p = subprocess.run([binary, file, host], timeout=5, capture_output=True, text=True)
    except subprocess.TimeoutExpired:
        return {"status": "timeout"}
    if p.returncode:
        return {"status": "crash", "error": p.stderr[:500]}
    return json.loads(p.stdout)


def repeated(binary, path, host, repeats, reset=lambda: None):
    samples = []
    for _ in range(repeats):
        reset()
        result = sample(binary, path, host)
        samples.append(result)
        if result["status"] != "ok":
            break
    times = [s["run_ns"] for s in samples if s.get("run_ns") is not None]
    if times:
        result.update(run_ns=statistics.median(times), samples=times)
    if len({s["status"] for s in samples}) != 1:
        result["status"] = "unstable"
    return result


def main():
    from contract import Y2_REVISION, hosts
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("corpus", type=Path)
    p.add_argument("binary", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--revision", default=Y2_REVISION)
    args = p.parse_args()
    providers = hosts(args.revision)
    if hasattr(os, "sched_getaffinity"):
        os.sched_setaffinity(0, {max(os.sched_getaffinity(0))})
    with args.out.open("w") as output:
        for path in sorted(args.corpus.rglob("*.yu")):
            host = providers.get(str(path.relative_to(args.corpus)), "native")
            row = repeated(args.binary, path, host, 3)
            row["host"] = host
            print(json.dumps(dict(row, file=str(path.relative_to(args.corpus))), ensure_ascii=False),
                  file=output, flush=True)


if __name__ == "__main__":
    main()
