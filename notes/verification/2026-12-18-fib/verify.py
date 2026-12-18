"""Compare CLI behavior and check the depth boundary for closed recursion."""
from pathlib import Path
import subprocess
import sys
import tempfile

from compile_scripts import inputs


def run(binary, *args):
    p = subprocess.run([binary, *args], capture_output=True, stdin=subprocess.DEVNULL, timeout=10)
    return p.returncode, p.stdout, p.stderr


def check(before, after):
    files = inputs()
    assert len(files) == 40
    for script in files:
        for args in [("run", "--host", "mock-server", "--print-roots"), ("check", "--types-full")]:
            a, b = [run(binary, *args, script) for binary in (before, after)]
            assert a == b and a[0] == 0, (script, args, a, b)
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "main.yu"
        for param in ["n", "(n:int)", "(n:int):int", "n:int"]:
            for extra in ["", "\nsay [1, 2]"]:
                source.write_text(f"my fib {param} = if n < 2: n else: fib (n-1) + fib (n-2)\n"
                                  f"say (fib 4){extra}")
                for args in [("run", "--print-roots"), ("check", "--types-full")]:
                    a, b = [run(binary, *args, source) for binary in (before, after)]
                    assert a == b and a[0] == 0, (param, args, a, b)
                low, high = [run(after, "run", "--depth", str(d), source) for d in (4, 5)]
                assert low[0] == 1 and not low[1] and b"depth exceeded" in low[2], (param, low)
                assert high == (0, b"3\n" + (b"[1, 2]\n" if extra else b""), b""), (param, high)
        for bad in ["my f (x:int) = if true: 1 else: f false\nf 0",
                    "my f (x:int) = if true: 1 else: f 0\nf false",
                    "my f (x:int):bool = if x == 0: 1 else: f (x-1)\nf 2"]:
            source.write_text(bad)
            a, b = [run(binary, "check", "--types-full", source) for binary in (before, after)]
            assert a == b and a[0] == 1 and a[2], (bad, a, b)
    print("40 scripts, 8 recursive calls, 3 diagnostics agree. Depth limits checked.")


if __name__ == "__main__":
    check(*sys.argv[1:])
