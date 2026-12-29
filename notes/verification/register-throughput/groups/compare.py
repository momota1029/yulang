"""Linux CSV grouping, fresh processes or repeated calls on one logical CPU."""

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import random
import shutil
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
EXAMPLE = HERE.parents[3] / "examples" / "16_grouped_file.yu"
NAMES = ("before", "after", "polars", "duckdb", "data.table", "rust", "julia")


def prepare(path, rows, seed):
    rng = random.Random(seed)
    with path.open("w", encoding="ascii", newline="") as f:
        for _ in range(rows):
            f.write(f"{rng.randrange(1000)},{rng.randrange(10000)}\n")

    # Read the actual file independently. Count the overall totals directly
    # so a missing group cannot hide behind a matching per-group sum.
    groups = {}
    count = total = 0
    with path.open(encoding="ascii", newline="") as f:
        for left, right in csv.reader(f):
            k, v = int(left), int(right)
            if v >= 5000:
                n, s = groups.get(k, (0, 0))
                groups[k] = n + 1, s + v
                count += 1
                total += v
    lines = [str((k, *groups[k])) for k in sorted(groups)]
    lines.append(str((count, total)))
    expected = ("\n".join(lines) + "\n").encode("ascii")
    with path.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    info = dict(rows=rows, seed=seed, csv_bytes=path.stat().st_size, csv_sha256=digest,
                groups=len(groups), count=count, total=total,
                stdout_sha256=hashlib.sha256(expected).hexdigest())
    return expected, info


def installed_julia():
    # Invoke the installed binary directly, without an updater process.
    paths = list((Path.home() / ".julia/juliaup").glob("julia-*/bin/julia"))
    if len(paths) == 1:
        return paths[0]
    path = shutil.which("julia")
    if path and Path(path).resolve().name == "julia":
        return Path(path)
    return None


def command(name, args, path):
    if name in ("before", "after"):
        return [getattr(args, name).absolute(), "run", EXAMPLE, "--", path]
    if name in ("polars", "duckdb"):
        return [sys.executable, "-B", HERE / "groups.py", name, path]
    if name == "data.table":
        return ["Rscript", "--vanilla", HERE / "groups.R", path]
    if name == "julia":
        return [args.julia, "--startup-file=no", "--history-file=no",
                "--threads=1,0", "--gcthreads=1", HERE / "groups.jl", path]
    binary = path.with_name("rust")
    subprocess.run(["rustc", "-O", "--edition=2024", HERE / "groups.rs", "-o", binary],
                   check=True)
    return [binary, path]


def invoke(name, argv, expected, check):
    # Regular files avoid pipe backpressure or a reader thread in the
    # measured interval. Read and validate only after the child has exited.
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        actions = [(os.POSIX_SPAWN_DUP2, out.fileno(), 1),
                   (os.POSIX_SPAWN_DUP2, err.fileno(), 2)]
        if not check:
            start = perf_counter_ns()
        pid = os.posix_spawnp(argv[0], argv, os.environ, file_actions=actions)
        _, status, usage = os.wait4(pid, 0)
        if not check:
            wall_ns = perf_counter_ns() - start
        out.seek(0)
        err.seek(0)
        actual = out.read()
        errors = err.read().decode(errors="replace")
    if status:
        raise RuntimeError(f"{name} exited {os.waitstatus_to_exitcode(status)}\n{errors}")
    if errors:
        print(f"{name} stderr\n{errors}", file=sys.stderr)
    if actual != expected:
        offset = next((i for i, (x, y) in enumerate(zip(actual, expected)) if x != y),
                      min(len(actual), len(expected)))
        raise ValueError(f"{name} at byte {offset}, got {actual[offset:offset+64]!r}, "
                         f"expected {expected[offset:offset+64]!r}")
    if check:
        return None
    user_ns = round(usage.ru_utime * 1e9)
    sys_ns = round(usage.ru_stime * 1e9)
    return dict(wall_ns=wall_ns, cpu_ns=user_ns + sys_ns, user_ns=user_ns,
                sys_ns=sys_ns, rss_kib=usage.ru_maxrss)


def resident(args, path, expected):
    sys.path.insert(0, str(HERE.parent))
    from measure import build

    answer = path.with_suffix(".txt")
    answer.write_bytes(expected)
    binaries = {}
    commands = {}
    for name in args.only:
        if name in ("before", "after", "rust"):
            release = (args.after if name == "after" else args.before).resolve().parent
            if release not in binaries:
                binary = path.with_name(name)
                build(release, binary, HERE / "resident.rs")
                binaries[release] = binary
            argv = [binaries[release], name, path]
        else:
            argv = command(name, args, path)
        commands[name] = [*argv, "--resident", answer] + (["--check"] if args.check else [])
    return commands


def repeat(commands, args):
    for position, (name, argv) in enumerate(commands.items()):
        data = subprocess.check_output(argv, text=True, timeout=100).splitlines()
        if len(data) != (1 if args.check else 4):
            raise ValueError((name, data))
        for sample, line in enumerate(data):
            row = json.loads(line)
            if (row.pop("name"), row.pop("sample")) != (name, sample):
                raise ValueError(line)
            if args.check and row.get("checked") is not True:
                raise ValueError(line)
            yield sample, position, name, row


def fresh(commands, args, expected):
    for sample in range(1 if args.check else args.pairs + 1):
        order = list(commands)
        if sample % 2:
            order.reverse()
        for position, name in enumerate(order):
            if args.rss:
                # The original wait4 high-water mark can include the Python
                # parent image. Run from a small executable for RSS alone.
                with tempfile.NamedTemporaryFile() as peak:
                    argv = ["/usr/bin/time", "-o", peak.name, "-f", "%M", *commands[name]]
                    invoke(name, argv, expected, check=True)
                    stats = dict(rss_kib=int(peak.read()))
            else:
                stats = invoke(name, commands[name], expected, args.check)
            yield sample, position, name, stats


def run(args, path):
    expected, info = prepare(path, args.rows, args.seed)
    if args.resident:
        commands = resident(args, path, expected)
        trials = repeat(commands, args)
    else:
        commands = {name: list(map(str, command(name, args, path))) for name in args.only}
        trials = fresh(commands, args, expected)
    os.sched_setaffinity(0, {args.cpu})
    os.environ.update(
        YULANG_CACHE="off", POLARS_MAX_THREADS="1", POLARS_ASYNC_THREAD_COUNT="1",
        R_DATATABLE_NUM_THREADS="1", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1",
        MKL_NUM_THREADS="1", NUMEXPR_NUM_THREADS="1",
        RAYON_NUM_THREADS="1", JULIA_NUM_THREADS="1", JULIA_NUM_GC_THREADS="1",
    )
    results = {name: [] for name in commands}
    for sample, position, name, stats in trials:
        if args.check:
            print(f"{name} checked {info['groups']} groups and totals", file=sys.stderr)
            continue
        record = dict(sample=sample, position=position, name=name, cpu=args.cpu,
                      **info, **stats)
        print(json.dumps(record), flush=True)
        if sample:
            results[name].append(stats)
    if not args.check:
        for key, divisor in (("wall_ns", 1e6), ("cpu_ns", 1e6), ("rss_kib", 1024)):
            if (args.resident and key == "rss_kib") or (args.rss and key != "rss_kib"):
                continue
            unit = "MiB" if key == "rss_kib" else "ms"
            for name, samples in results.items():
                xs = [s[key] / divisor for s in samples]
                print(f"{name} {key} {median(xs):.3f} ({min(xs):.3f}–{max(xs):.3f}) {unit}",
                      file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path, nargs="?")
    parser.add_argument("--cpu", type=int, default=8)
    parser.add_argument("--rows", type=int, default=300_000)
    parser.add_argument("--seed", type=int, default=16001)
    parser.add_argument("--pairs", type=int, default=3, choices=(1, 3, 5),
                        help="measured rounds after warmup sample 0")
    parser.add_argument("--julia", type=Path, default=installed_julia())
    parser.add_argument("--only", choices=NAMES, nargs="+")
    parser.add_argument("--check", action="store_true", help="validate once without timing")
    parser.add_argument("--resident", action="store_true", help="reuse loaded code across trials")
    parser.add_argument("--rss", action="store_true", help="measure only peak RSS via GNU time")
    args = parser.parse_args()
    if args.rss and (args.resident or args.check):
        parser.error("RSS measurement requires fresh processes and timing enabled")
    if args.resident and args.pairs != 3:
        parser.error("resident workers use three measured rounds")
    if not args.only:
        args.only = [n for n in NAMES if n not in ("after", "julia") or getattr(args, n)]
    if "after" in args.only and not args.after:
        parser.error("supply the second Yulang CLI for after")
    if "julia" in args.only and not args.julia:
        parser.error("specify an installed Julia binary with --julia")
    if args.rows <= 0:
        parser.error("--rows must be positive")
    if args.cpu not in os.sched_getaffinity(0):
        parser.error("requested CPU is outside current affinity")
    with tempfile.TemporaryDirectory() as tmp:
        run(args, Path(tmp) / "input.csv")


if __name__ == "__main__":
    main()
