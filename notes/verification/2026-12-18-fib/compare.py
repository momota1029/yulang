"""Compare two release builds on the same inputs with alternating process order."""
from contextlib import ExitStack
from pathlib import Path
from statistics import median
import subprocess
import sys


def build(target, output):
    release = Path(target) / "release"
    dirs = [release / "deps", *release.glob("build/*/*/out")]
    args = ["rustc", "--edition=2024", "-O"]
    for directory in dirs:
        args.extend(["-L", f"dependency={directory}"])
    for name in ("yu_core", "mimalloc"):
        library, = [p for d in dirs for p in d.glob(f"lib{name}-*.rlib")]
        args.extend(["--extern", f"{name}={library}"])
    subprocess.run([*args, Path(__file__).with_name("measure.rs"), "-o", output], check=True)


def compare(programs):
    with ExitStack() as stack:
        children = []
        for program in programs:
            proc = stack.enter_context(subprocess.Popen(
                [program], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True))
            stack.callback(proc.terminate)
            assert proc.stdout.readline().strip() == "ready"
            children.append(proc)
        for index, name in enumerate(["plain", "plain_list", "typed", "typed_list"]):
            rows = [[], []]
            for pair in range(4):
                for i in (pair % 2, 1 - pair % 2):
                    child = children[i]
                    print(index, file=child.stdin, flush=True)
                    ns = int(child.stdout.readline())
                    if pair:
                        rows[i].append(ns)
            print(name, *rows, flush=True)
            for row in rows:
                print(f"{median(row)/1e6:.3f} ({min(row)/1e6:.3f}–{max(row)/1e6:.3f})")
            print(f"{median(rows[1])/median(rows[0])-1:+.1%}")
        for child in children:
            child.stdin.close()
            if child.wait(timeout=10) != 0:
                raise RuntimeError("measurement failed")


if __name__ == "__main__":
    if sys.argv[1] == "--link":
        build(*sys.argv[2:])
    else:
        before, after = sys.argv[1:]
        compare([before, after])
