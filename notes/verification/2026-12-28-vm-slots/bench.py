"""Compare checked scripts, one request at a time on the same logical CPU."""
from contextlib import ExitStack
import json
import os
from pathlib import Path
import subprocess
import sys


def compare(w, task, src, kind, font, reverse, candidate):
    workers = {}
    versions = ["before", candidate]
    if reverse:
        versions.reverse()
    fields = ["ns"] if kind == "run" else ["allocs", "reallocs", "bytes", "peak_growth"]
    with ExitStack() as stack:
        expected = None
        for v in versions:
            dest = w / f"{task}-{kind}-{v}.commands"
            proc = stack.enter_context(subprocess.Popen(
                [w / f"{kind}-{v}", src, dest, *font],
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
            ))
            if proc.stdout.readline().strip() != "ready":
                raise RuntimeError((task, kind, v))
            workers[v] = proc, dest
        # One warm-up, followed by three pairs. Keep allocations separate.
        for i in range(4 if kind == "run" else 1):
            for v in versions[::1 if i % 2 == 0 else -1]:
                proc, dest = workers[v]
                print(i, file=proc.stdin, flush=True)
                values = list(map(int, proc.stdout.readline().split()))
                row = dict(zip(fields, values, strict=True))
                data = dest.read_bytes()
                if expected is None:
                    expected = data
                if data != expected:
                    raise ValueError((task, v, i, "commands differ"))
                print(json.dumps(dict(task=task, mode=kind, version=v,
                                      sample=i, output=len(data), **row)), flush=True)
        for proc, dest in workers.values():
            proc.stdin.close()
            if proc.wait(timeout=15):
                raise RuntimeError((dest, proc.returncode))


if __name__ == "__main__":
    root = Path(sys.argv[1])
    group, candidate = sys.argv[2:]
    jobs = [
        ("paths", "examples/yumark_paths/main.yu"),
        ("graphics", "examples/yumark_graphics/main.yu"),
        ("polyline", "notes/verification/2026-12-27-render/polyline.yu"),
    ]
    font = []
    if group == "balance":
        for prefix, font in [
            ("flow_", [Path(os.environ["YUMARK_FONTS"]) / "latinmodern-math.otf"]),
            ("", []),
        ]:
            for name, source in jobs[:2]:
                label = "repeat_" + prefix + name
                compare(root, label, source, "run", font, True, candidate)
                output = root / f"{label}-run-before.commands"
                reference = root / f"{prefix}{name}-run-before.commands"
                if output.read_bytes() != reference.read_bytes():
                    raise ValueError((label, "repeat differs"))
        sys.exit(0)
    if group == "flow":
        font = [Path(os.environ["YUMARK_FONTS"]) / "latinmodern-math.otf"]
        jobs = [("flow_" + name, src) for name, src in jobs[:2]]
    elif group == "reverse":
        jobs = [("reverse", jobs[2][1])]
    elif group != "html":
        raise ValueError(group)
    for label, source in jobs:
        compare(root, label, source, "run", font, group == "reverse", candidate)
        if group == "reverse":
            reference = root / "polyline-run-before.commands"
        else:
            compare(root, label, source, "count", font, False, candidate)
            reference = root / f"{label}-count-before.commands"
        if (root / f"{label}-run-before.commands").read_bytes() != reference.read_bytes():
            raise ValueError((label, "output differs"))
