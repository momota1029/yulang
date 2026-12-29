"""Check a varying threshold, the selected payload and the prior prefix."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-29-column-scans"))
from balance import measure, report

CASES = ("increasing", "scattered", "prefix", "payload", "integer", "bools")


def prepare(folder, case, mode):
    src = folder / (case + ".yu")
    out = src.with_suffix(".out")
    shuffled = case != "increasing"
    n = 200_000
    expr = "std::int::mod(7919*i,16381)" if shuffled else "i"
    xs = [(7919*i) % 16381 if shuffled else i for i in range(n)]
    if case == "bools":
        expr = f"{expr} < 7813"
        target = "xs[i]"
        keep = lambda v: v < 7813
    elif case == "integer":
        target = "7813 < xs[i]"
        keep = lambda v: 7813 < v
    else:
        expr = f"0.25*{expr}-1024.0"
        xs = [0.25*i - 1024.0 for i in xs]
        target = "xs[i] > 750.0"
        keep = lambda v: v > 750.0
        if case == "payload":
            target = "not (750.0 < xs[i])"
            keep = lambda v: not 750.0 < v
    prefix = [91, -22] if case == "prefix" else []
    val = "xs[i]" if case == "payload" else "i"
    body = prefix + [v if case == "payload" else i for i, v in enumerate(xs) if keep(v)]
    prep = mode == "prepared"
    program = f"my xs = (0..<{n}).map: \\i -> {expr}\n"
    if prep:
        program += "say 0\n"
    program += f"my take a i = if {target}: a+[{val}] else: a\n"
    program += f"my p = (0..<{n}).fold {prefix} take\n"
    if prep:
        program += "say 1\n"
    indices = [0, 1, 2, len(body)//2, len(body)-1]
    program += "say (builtin::length p, " + ", ".join(f"p[{i}]" for i in indices) + ")\n"
    src.write_text(program)
    result = str((len(body), *(body[i] for i in indices)))
    out.write_text(("0\n1\n" if prep else "") + result + "\n")
    return src, out


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            tasks = [("prepared", t) for t in (sys.argv[3:] or CASES)]
            measure(Path(tmp), list(map(Path, sys.argv[1:3])), tasks, prepare)
