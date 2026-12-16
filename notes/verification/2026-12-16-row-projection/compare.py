"""Compare two persistent inline_probe binaries from the repository root."""
from contextlib import ExitStack
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile


def program(size):
    source = Path("examples/yumark_inline_tree.yu").read_text()
    joins = []

    def tree(first, count):
        if count == 1:
            return "abc"[first % 3]
        half = count // 2
        left = tree(first, half)
        right = tree(first + half, count - half)
        name = f"part{len(joins)}"
        joins.append(f"my {name} = branch {left} {right}")
        return name

    root = tree(0, size)
    original = "my doc = branch a (branch b c)"
    assert source.count(original) == 1
    return source.replace(original, "\n".join(joins + [f"my doc = {root}"]))


def compare(before, after):
    with tempfile.TemporaryDirectory() as root, ExitStack() as stack:
        runners = [
            stack.enter_context(subprocess.Popen(
                [exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE
            )) for exe in (before, after)
        ]
        for n in [64, 128, 256]:
            path = Path(root) / f"balanced{n}.yu"
            path.write_text(program(n))
            samples = [[], []]
            expected = None
            for trial in range(4):
                for version in (trial % 2, 1 - trial % 2):
                    p = runners[version]
                    p.stdin.write(f"{path}\n".encode())
                    p.stdin.flush()
                    time_ns, result = p.stdout.readline().split(b" ", 1)
                    if expected is None:
                        expected = result
                    assert expected == result and result
                    ms = round(int(time_ns) / 1e6, 2)
                    if trial:
                        samples[version].append(ms)
                    print(n, trial, version, ms, flush=True)
            print("median", n, [median(s) for s in samples], flush=True)
        for p in runners:
            p.stdin.close()
            assert p.wait() == 0


if __name__ == "__main__":
    compare(*sys.argv[1:])
