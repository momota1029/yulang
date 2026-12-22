"""Prepare paired front-end probes from the current checkout, or time two builds."""
import argparse
import json
import statistics
import subprocess
import time
from contextlib import ExitStack, contextmanager
from pathlib import Path


def build(folder):
    folder.mkdir(parents=True, exist_ok=True)
    cmd = ["cargo", "build", "--release", "--locked", "-p", "yu-core",
           "--lib", "--features", "cps-experiment", "--message-format=json-render-diagnostics"]
    artifacts = subprocess.check_output(cmd, text=True)
    dependencies, native, libraries = set(), set(), {}
    for line in artifacts.splitlines():
        message = json.loads(line)
        if message["reason"] == "build-script-executed":
            native.add(message["out_dir"])
        if message["reason"] != "compiler-artifact":
            continue
        for file in message["filenames"]:
            if file.endswith((".so", ".rlib")):
                dependencies.add(Path(file).parent)
            if file.endswith(".rlib"):
                libraries[message["target"]["name"]] = file
    cmd = ["rustc", "--edition=2024", "-O", Path(__file__).with_name("prepare.rs")]
    for dep in sorted(dependencies):
        cmd.extend(["-L", f"dependency={dep}"])
    for dep in sorted(native):
        cmd.extend(["-L", f"native={dep}"])
    for name in ("yu_core", "mimalloc"):
        cmd.extend(["--extern", f"{name}={libraries[name]}"])
    subprocess.run([*cmd, "-o", folder / "resident"], check=True)
    subprocess.run([*cmd, "--cfg", "counts", "-o", folder / "alloc"], check=True)


@contextmanager
def resident(executable):
    with subprocess.Popen([executable], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, text=True) as process:
        try:
            yield process
        finally:
            process.stdin.close()
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                process.kill()
                raise
        if process.returncode:
            raise RuntimeError((executable, process.returncode))


def prepare(process, source, repeat):
    print(repeat, source, file=process.stdin, flush=True)
    line = process.stdout.readline()
    if not line:
        raise RuntimeError((source, process.poll()))
    selected, phase, total, wall = line.split()
    return selected, [int(x) / (1e6 * repeat) for x in (phase, total, wall)]


def cold(executable, source, repeat):
    start = time.perf_counter_ns()
    proc = subprocess.run([executable, "run", source], capture_output=True,
                          timeout=30, check=True)
    return (proc.stdout, proc.stderr), [(time.perf_counter_ns() - start) / 1e6]


def show(pair):
    medians = []
    for xs in pair:
        medians.append(statistics.median(xs))
        print(f"{medians[-1]:.3f}[{min(xs):.3f},{max(xs):.3f}]", end=" ")
    print(f"{medians[0] / medians[1]:.3f}x", end="  ")


def compare(args):
    if args.n < 1 or args.repeat < 1 or args.before.resolve() == args.after.resolve():
        raise ValueError("use two distinct executables and positive counts")
    with ExitStack() as stack:
        subjects = [args.before, args.after]
        if args.mode == "prepare":
            subjects = [stack.enter_context(resident(x)) for x in subjects]
            run = prepare
            print("selected registers, preparation CPU, total CPU, wall (ms)")
        else:
            run = cold
            print("run wall (ms)")
        for source in args.sources:
            samples = [[], []]
            expected = None
            for i in range(-1, args.n):
                for j in ((0, 1) if i % 2 == 0 else (1, 0)):
                    result, values = run(subjects[j], source, 1 if i < 0 else args.repeat)
                    if expected is None:
                        expected = result
                    if expected != result:
                        raise AssertionError((source, i, j, expected, result))
                    if i >= 0:
                        samples[j].append(values)
            print(source, end=" ")
            if args.mode == "prepare":
                print(expected, end=" ")
            for pair in zip(*(zip(*rows) for rows in samples)):
                show(pair)
            print(flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    modes.add_parser("build").add_argument("folder", type=Path)
    for kind in ("prepare", "cold"):
        task = modes.add_parser(kind)
        task.add_argument("before", type=Path)
        task.add_argument("after", type=Path)
        task.add_argument("sources", type=Path, nargs="+")
        task.add_argument("-n", type=int, default=3, help="measured pairs after one warm-up")
        if kind == "prepare":
            task.add_argument("--repeat", type=int, default=1, help="requests per sample")
        else:
            task.set_defaults(repeat=1)
    args = parser.parse_args()
    if args.mode == "build":
        build(args.folder)
    else:
        compare(args)
