"""Compare two persistent inline_probe binaries from the repository root."""
from contextlib import ExitStack
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile


def program(size, distinct=False, mixed=False):
    source = Path("examples/yumark_inline_tree.yu").read_text()
    joins = []

    def tree(first, count):
        if count == 1:
            if distinct:
                name = f"item{first}"
                body = f'word {{ text:"{first}", }}'
                if mixed and first % 3 == 1:
                    body = 'formula { n:ask::get(), }'
                if mixed and first % 3 == 2:
                    body = 'word { text:read::next(), }'
                joins.append(f'my {name} = leaf (\\_ -> {body})')
                return name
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


def workloads():
    for n in (256, 512, 1024):
        yield f"balanced{n}", program(n)
    yield "distinct512", program(512, distinct=True)
    yield "functions512", (
        "my apply f x = f x\nmy identity x = x\n"
        + "".join(f"my p{i} = apply identity\n" for i in range(512))
        + 'say (p0 true)\nsay (p511 42)\n'
    )


def interfaces():
    for n in (256, 512, 1024):
        yield f"distinct{n}", program(n, distinct=True)
    yield "mixed512", program(512, distinct=True, mixed=True)
    yield "balanced1024", program(1024)
    yield "closures512", (
        "my apply f x = f x\n"
        + "".join(f"my f{i} = apply (\\_ -> {i})\nmy p{i} = apply f{i}\n" for i in range(512))
        + "say (p0 true)\nsay (p511 42)\n"
    )


def compare(before, after, inputs=None):
    if inputs is None:
        inputs = ((f"balanced{n}", program(n)) for n in [64, 128, 256])
    with tempfile.TemporaryDirectory() as root, ExitStack() as stack:
        runners = [
            stack.enter_context(subprocess.Popen(
                [exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE
            )) for exe in (before, after)
        ]
        for n, source in inputs:
            path = Path(root) / f"{n}.yu"
            path.write_text(source)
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
    if sys.argv[1:2] == ["--interfaces"]:
        compare(*sys.argv[2:], inputs=interfaces())
    elif sys.argv[1:2] == ["--prefixes"]:
        compare(*sys.argv[2:], inputs=workloads())
    else:
        compare(*sys.argv[1:])
