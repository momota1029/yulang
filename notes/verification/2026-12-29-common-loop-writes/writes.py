"""Compare branches that always or only sometimes write at the loop index."""
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
base = runpy.run_path(str(D.parent / "2026-12-29-native-read-ranges/reading.py"))
balance, reading = base["balance"], base["prepare"]


def prepare(folder, key, mode):
    if not key.startswith(("branch-", "skip-")):
        return reading(folder, key, mode)
    case, size = key.split("-")
    n = int(size)
    other = "        else: &out[i] = 0-i\n" if case == "branch" else ""
    src = folder / f"{key}.yu"
    src.write_text(f"""my update(n:int) =
    my $out:array int = [..(0..<n)]
    my saved = $out
    for i in 0..<n:
        if builtin::int_mod i 3 == 0: &out[i] = i+1
{other}    ($out, saved[n-1])
say 0
my p = update {n}
say 1
say p
""")
    out = src.with_suffix(".out")
    result = [i+1 if i % 3 == 0 else -i if other else i for i in range(n)]
    out.write_text(f"0\n1\n({result}, {n-1})\n")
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
