"""Check every cell of the measured Gram matrix with exact integer sums."""
from ast import literal_eval
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main(binary):
    source = Path(__file__).with_name("gram.yu").read_text()
    program, marker, _ = source.rpartition("\nsay:")
    if not marker:
        raise ValueError("missing result expression in gram.yu")
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "full.yu"
        path.write_text(f"{program}\nsay g\n")
        result = subprocess.check_output(
            [binary, "run", "--depth", "131072", path],
            env=dict(os.environ, YULANG_CACHE="off"), timeout=30, text=True,
        )
    actual = literal_eval(result)
    n = 96
    # Scale the inputs by 256 so every product and sum is an integer.
    rows = [[1024 if i == k else i - k for k in range(n)] for i in range(n)]
    if len(actual) != n or any(len(row) != n for row in actual):
        raise ValueError("unexpected result shape")
    for i, x in enumerate(rows):
        for j, y in enumerate(rows):
            want = sum(a * b for a, b in zip(x, y)) / 65536
            if actual[i][j] != want:
                raise ValueError((i, j, actual[i][j], want))
    print(f"{n * n} cells agree with the scaled integer result")


if __name__ == "__main__":
    main(sys.argv[1])
