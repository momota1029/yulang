"""Top-level references, captured references and unchanged local paths."""
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-29-column-scans"))
import balance

CASES = ("global", "captured", "local", "increment", "two", "mask")


def prepare(folder, name, mode, n=200000):
    base = rf"""my xs = (0..<{n+2}).map: \i -> std::int::mod(i,1021)*0.25-112.0
my n = (builtin::length xs)-2"""
    expr = "$s + xs[i+1] - xs[i-1]"
    def x(i):
        return (i % 1021) * 0.25 - 112.0
    v = 0.0
    for i in range(1, n+1):
        v = v + x(i+1) - x(i-1)
    if name == "local":
        base += f"""
my run n xs =
    my $s = 0.0
    for i in 1..<(n+1):
        &s = {expr}
    $s"""
        body = "my p = run n xs"
    elif name == "captured":
        base += f"""
my run n xs =
    my $s = 0.0
    my step k =
        for i in 1..<(k+1):
            &s = {expr}
        $s
    step n"""
        body = "my p = run n xs"
    elif name == "global":
        body = f"""my $s = 0.0
for i in 1..<(n+1):
    &s = {expr}
my p = $s"""
    elif name == "increment":
        body = """my $s = 0
for i in 0..<n:
    &s = $s+i
my p = $s"""
        v = n*(n-1)//2
    elif name == "two":
        body = """my $s = 0
my $t = 0
for i in 0..<n:
    &s = $s + 1
    &t = $t + $s
my p = $t"""
        v = n*(n+1)//2
    elif name == "mask":
        body = """my $s = 0
for i in 0..<n:
    if xs[i]>0.0: &s = $s+1
my p = $s"""
        v = sum(1 for i in range(n) if x(i)>0)
    else:
        raise ValueError(name)
    src, out = (folder / f"{name}.{end}" for end in ("yu", "out"))
    src.write_text(f"{base}\nsay 0\n{body}\nsay 1\nsay p\n")
    out.write_text(f"0\n1\n{v}\n")
    return src, out

if __name__ == "__main__":
    if sys.argv[1] in ("--full", "--inputs"):
        for case in sys.argv[4:] or CASES:
            prepare(Path(sys.argv[2]), case, "full" if sys.argv[1] == "--full" else "prepared", int(sys.argv[3]))
    else:
        balance.COUNT = int(sys.argv[1])
        if len(sys.argv) == 3:
            balance.report(Path(sys.argv[2]))
        else:
            os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
            cases = sys.argv[4:] or CASES
            with TemporaryDirectory() as tmp:
                balance.measure(Path(tmp), list(map(Path, sys.argv[2:4])),
                                [("prepared", c) for c in cases], prepare)
