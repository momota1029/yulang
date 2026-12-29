"""Isolate repeated integer creation and the conversion to mid-ranks."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-ascending-order"))
import probe

FILL = {
    "map": r"""    (0..<n).map: \_ -> value""",
    "index": """    my $out = ids
    for i in 0..<n: &out[i] = value
    $out""",
    "indirect": """    my $out = ids
    for i in 0..<n: &out[ids[i]] = value
    $out""",
    "multiply": r"""    (0..<n).map: \i -> value+0*i""",
}


def prepare(folder, variant, case, n=65536):
    mode, other = case.split("-")
    expr = "fill ids"
    result = n + 1
    if mode == "rank":
        expr = rf"({expr}).map: \r -> 0.5*r"
        result *= 0.5
    src = folder / f"{case}-{variant}.yu"
    src.write_text(f"""my fill(ids:list int) =
    my n = builtin::length ids
    my value = n+1
{FILL[other if variant else 'map']}
my ids = [..(0..<{n})]
say 0
my p = {expr}
say 1
say p
""")
    out = src.with_suffix(".out")
    out.write_text(f"0\n1\n{[result]*n}\n")
    return src, out


if __name__ == "__main__":
    probe.prepare = prepare
    probe.LOOPS = (0, 1)
    probe.CASES = [f"{m}-{v}" for m in ("fill", "rank") for v in list(FILL)[1:]]
    probe.balance.COUNT = 16
    if Path(sys.argv[1]).is_file():
        probe.balance.report(Path(sys.argv[1]))
    else:
        with TemporaryDirectory() as tmp:
            probe.samples(Path(tmp), Path(sys.argv[1]).resolve())
