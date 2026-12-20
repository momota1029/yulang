"""Check grouped training and evaluation against two pre-split files."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

EXAMPLES = Path(__file__).resolve().parents[2] / "examples"


def held_out(key):
    h = 0
    for byte in key.encode("utf-8"):
        h = (257 * h + byte) % 2147483647
    return h % 5 == 0


def check(binary, tmp):
    def run(*args):
        return subprocess.check_output(
            [binary, "run", EXAMPLES / "22_variable_fit.yu", "--", *args],
            env=dict(os.environ, TMPDIR=str(tmp)), timeout=60,
        )

    data = tmp / "input.csv"
    paths = [tmp / "train.csv", tmp / "test.csv"]
    groups = [f"P{i:07}" for i in range(1, 1001)]
    assert sum(map(held_out, groups)) == 200
    omitted = [0, 0]
    kept = [0, 0]
    rows = (EXAMPLES / "fit-train.csv").read_text().splitlines()
    with data.open("w") as out, paths[0].open("w") as train, paths[1].open("w") as test:
        # Each group reappears at intervals of 1,000 rows across read blocks.
        for j, row in enumerate(rows):
            for i, group in enumerate(groups):
                side = held_out(group)
                if (i + 31 * j) % 97 == 0:
                    omitted[side] += 1
                    fields = "NA," + row.split(",", 1)[1]
                else:
                    kept[side] += 1
                    print(row, file=(train, test)[side])
                    fields = row.replace(",", "e0,", 1)
                print(group, fields, sep=",", file=out)

    expected = run(*paths) + (
        f"train rows {kept[0]}\nomitted train rows {omitted[0]}\nomitted test rows {omitted[1]}\n"
    ).encode()
    for opts in [[], ["--reread"]]:
        actual = run("--group-split", data, "--drop-missing", *opts)
        assert actual == expected, (opts, actual, expected)
        assert set(tmp.iterdir()) == {data, *paths}
    print(f"train/test rows kept {kept}, omitted {omitted}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    with TemporaryDirectory() as directory:
        check(parser.parse_args().binary.resolve(), Path(directory))
