"""Pair fresh CLI invocations with preparation in two resident workers on Linux."""
import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile
import time

PROBE = Path(__file__).resolve().parents[1] / "2026-12-22-inference-costs/bench.py"
probe = runpy.run_path(str(PROBE))


def cli(exe, path, home, expected):
    env = os.environ.copy()
    env["XDG_CACHE_HOME"] = str(home)
    previous = None
    times = {}
    for mode in ("off", "first", "hit"):
        if mode == "off":
            env["YULANG_CACHE"] = "off"
        else:
            env.pop("YULANG_CACHE", None)
        start = time.perf_counter_ns()
        p = subprocess.run([exe, "run", path], capture_output=True, timeout=30, env=env)
        times[mode] = (time.perf_counter_ns() - start) / 1e6
        if p.returncode or p.stderr or p.stdout != expected:
            raise RuntimeError((path, mode, p.returncode, p.stdout, p.stderr))
        images = list((home / "yulang/checked").glob("*.yuc"))
        if mode == "off":
            if images:
                raise RuntimeError("unexpected image with cache off")
            continue
        image, = images
        info = image.stat()
        stamp = (image.name, info.st_ino, info.st_mtime_ns, info.st_size)
        if previous is not None and previous != stamp:
            raise RuntimeError("image replaced on repeat")
        previous = stamp
    return times


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("sources", type=Path, nargs="+")
    parser.add_argument("--pairs", type=int, default=7)
    parser.add_argument("--cpu", type=int, default=8)
    args = parser.parse_args()
    if args.pairs < 1 or args.before.samefile(args.after):
        parser.error("use positive pairs and two builds")
    os.sched_setaffinity(0, {args.cpu})
    os.environ["YULANG_CACHE"] = "off"
    with ExitStack() as stack:
        builds = {"baseline": args.before, "candidate": args.after}
        workers = {key: stack.enter_context(probe["resident"](directory / "resident"))
                   for key, directory in builds.items()}
        for source in args.sources:
            expected = source.with_suffix(".out").read_bytes()
            for sample in range(args.pairs + 1):
                for key in builds if sample % 2 == 0 else reversed(builds):
                    selected, ms = probe["prepare"](workers[key], source, 1)
                    if selected != "true":
                        raise RuntimeError((source, key, selected))
                    with tempfile.TemporaryDirectory() as tmp:
                        times = cli(builds[key] / "yulang", source, Path(tmp), expected)
                    print(json.dumps(dict(case=source.name, sample=sample, build=key, cpu=args.cpu,
                                          prepare=ms[0], total=ms[1], wall=ms[2], **times)),
                          flush=True)


if __name__ == "__main__":
    main()
