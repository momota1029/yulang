"""Read-only ranges, packed readers, and the first pass of a stable merge."""
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
generator = runpy.run_path(str(D.parent / "2026-12-29-ascending-order/measure.py"))
balance, library = generator["balance"], generator["prepare"]


def prepare(folder, key, mode):
    if key.startswith("order-"):
        return library(folder, key, mode)
    case, size = key.split("-")
    n = int(size)
    assert case in ("range", "packed", "mixed", "switch")
    if case == "packed":
        expr = rf"(0..<{n}).map: \i -> i*i+11"
        values = [i*i+11 for i in range(n)]
    else:
        expr = f"[..(-17..<{n-17})]"
        values = list(range(-17, n-17))
    index = "n-1-i"
    ids = list(reversed(range(n)))
    if case == "mixed":
        ids = [(i*101+17) % n for i in range(n)]
        index = "positions[i]"
    extra = ", positions:list int" if case == "mixed" else ""
    setup = extra_value = ""
    if extra:
        setup = rf"my at = (0..<{n}).map: \i -> std::int::mod(i*101+17,{n})" + "\n"
        extra_value = ",at"
    run = f"reorder(values,{n}{extra_value})"
    if case == "switch":
        setup = rf"my packed = (0..<{n}).map: \i -> i*i+11" + "\n"
        run = f"(reorder(packed,{n}), {run})"
    src = folder / f"{key}.yu"
    src.write_text(f"""my reorder(xs:list int, n:int{extra}) =
    my $out:array int = [..(0..<n)]
    my saved = $out
    for i in 0..<n:
        &out[i] = xs[{index}]
    ($out, saved[n-1], xs[0])
my values = {expr}
{setup}say 0
my p = {run}
say 1
say p
""")
    out = src.with_suffix(".out")
    result = [values[i] for i in ids]
    answer = f"({result}, {n-1}, {values[0]})"
    if case == "switch":
        first = [i*i+11 for i in ids]
        answer = f"(({first}, {n-1}, 11), {answer})"
    out.write_text(f"0\n1\n{answer}\n")
    return src, out


if __name__ == "__main__":
    balance.COUNT = 16
    if sys.argv[1] == "--inputs":
        for key in sys.argv[3:]:
            prepare(Path(sys.argv[2]), key, "prepared")
    elif len(sys.argv) == 2:
        balance.report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            balance.measure(Path(tmp), list(map(Path, sys.argv[1:3])),
                            [("prepared", key) for key in sys.argv[3:]], prepare)
