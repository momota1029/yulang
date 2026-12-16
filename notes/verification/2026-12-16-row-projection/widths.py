"""Group up to 32 children without changing the order of binary joins."""
from contextlib import ExitStack
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile

from compare import interfaces, program


def packed(size, width, mixed):
    if width not in (2, 4, 8, 16, 32) or size < 1:
        raise ValueError((size, width))
    source = program(size, distinct=True, mixed=mixed)
    definitions = {}
    bindings = []

    def page(shape):
        # The key includes the shape, not just the number of children.
        if shape in definitions:
            return definitions[shape][0]
        params = []
        results = []

        def join(tree):
            if tree is None:
                name = f"x{len(params)}"
                params.append(f"{name}: _ -> [_] _")
                results.append(f"my v{name} = {name} pack f")
                return f"v{name}"
            left, right = map(join, tree)
            name = f"out{len(results)}"
            results.append(f"my {name} = f.join_inline (pack {left} {right})")
            return name

        body = join(shape)
        if len(params) == 2:
            return "branch"
        name = f"page{len(definitions)}"
        code = "\n    ".join([*results, body])
        definitions[shape] = name, f"my {name}({', '.join(params)}, pack, f) =\n    {code}"
        return name

    def tree(start, n):
        if n == 1:
            return f"item{start}"
        args = []

        # InlineTree.groupTop. Finish the entire left subtree, including
        # any joins in this group, before starting the right one.
        def split(i, count, slots):
            if count == 1 or slots == 1:
                args.append(tree(i, count))
                return None
            half = count // 2
            return (split(i, half, slots // 2),
                    split(i + half, count - half, slots // 2))

        name = page(split(start, n, width))
        key = f"part{len(bindings)}"
        call = f"{name} {args[0]} {args[1]}" if name == "branch" else f"{name}({', '.join(args)})"
        bindings.append(f"my {key} = {call}")
        return key

    root = tree(0, size)
    before, after = source.split("my doc = ", 1)
    leaves = [line for line in before.splitlines() if not line.startswith("my part")]
    lines = [*leaves, *(body for _, body in definitions.values()), *bindings,
             f"my doc = {root}", after.split("\n", 1)[1]]
    return "\n".join(lines)


def cases():
    # Check observable order on uneven, effectful trees without timing them.
    for size in (5, 33, 1024):
        yield str(size), size == 1024, {
            width: packed(size, width, mixed=size != 1024)
            for width in (2, 4, 8, 16, 32)
        }
    for name, source in interfaces():
        if name in ("mixed512", "closures512"):
            yield name, True, {2: source}


def compare_widths(before, after):
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
        runners = [
            stack.enter_context(subprocess.Popen(
                [probe], stdin=subprocess.PIPE, stdout=subprocess.PIPE
            )) for probe in (before, after)
        ]
        for label, timed, sources in cases():
            samples = {(w, v): [] for w in sources for v in (0, 1)}
            paths = {}
            for width, source in sources.items():
                path = Path(tmp) / f"width{width}.yu"
                path.write_text(source)
                paths[width] = path
            expected = None
            for trial in range(4 if timed else 1):
                for width in (paths if trial % 2 == 0 else reversed(paths)):
                    for version in (trial % 2, 1 - trial % 2):
                        probe = runners[version]
                        probe.stdin.write(f"{paths[width]}\n".encode())
                        probe.stdin.flush()
                        elapsed, result = probe.stdout.readline().split(b" ", 1)
                        if expected is None:
                            expected = result
                        if result != expected or not result:
                            raise ValueError(f"mismatch for {label} at width {width}, version {version}")
                        if trial:
                            samples[width, version].append(int(elapsed) / 1e6)
            if timed:
                for (width, version), row in samples.items():
                    print(label, width, version, *(f"{v:.2f}" for v in (median(row), min(row), max(row))))
            else:
                print("matched", label)
        for runner in runners:
            runner.stdin.close()
            if runner.wait():
                raise RuntimeError("probe exited unsuccessfully")


if __name__ == "__main__":
    compare_widths(*sys.argv[1:])
