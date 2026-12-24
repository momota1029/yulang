#!/usr/bin/env python3
"""Exercise .pairs and compressed .pairs input and publication on artificial tables."""

import argparse
import gzip
from pathlib import Path
import sys
import tempfile

from compare_fastq import run

HERE = Path(__file__).resolve().parent
EXAMPLE = HERE.parents[1] / "examples/bioc/pairs/count.yu"
COLUMNS = "#columns: readID chrom1 pos1 chrom2 pos2 strand1 strand2 label code\n"
STANDARD = "## pairs format v1.0\n#chromsize: ax 11\n#chromsize: bx 15\n" + COLUMNS
PAIRTOOLS = "## pairs format v1.0.0\n" + COLUMNS
ROWS = "r1\tax\t1\tbx\t15\t+\t-\ta b\t01\n.\t!\t0\tax\t7\t-\t.\t雪\t\n"


def check(cli, root, source, expected=None, error=None):
    target = root / "validated.pairs"
    stdout = run(sys.executable, "-B", HERE / "to_pairs.py", "--cli", cli, source, target,
                 error=error)
    if stdout:
        raise AssertionError(stdout[:128])
    if error:
        if target.exists():
            raise AssertionError("partial output file published")
        return
    data = target.read_bytes()
    if data != expected:
        raise AssertionError((source, len(data), data[:130]))
    target.unlink()


def verify(cli, root, plain):
    src = root / "artificial contacts.pairs"
    for header in [STANDARD, PAIRTOOLS, STANDARD.replace("chrom1", "chr1").replace("chrom2", "chr2")]:
        data = header + ROWS
        src.write_bytes(data.replace("\n", "\r\n").rstrip("\r\n").encode())
        check(cli, root, src, data.encode())
        n = run(cli, "run", EXAMPLE, "--", src)
        if n != (b"(2, 1, [])\n" if header == PAIRTOOLS else b"(2, 1, [ax, bx])\n"):
            raise AssertionError(n)
    src.write_bytes(STANDARD.encode())
    check(cli, root, src, STANDARD.encode())

    # Include enough header labels to exercise collisions and probing.
    chromosomes = [f"ref{i}" for i in range(200)]
    sizes = "".join(f"#chromsize: {chrom} {i+1}\n" for i,chrom in enumerate(chromosomes))
    rows = "".join(f"r{i}\t{chrom}\t{i+1}\t{chrom}\t1\t+\t-\tnote\t{i}\n"
                   for i,chrom in enumerate(chromosomes))
    table = "## pairs format v1.0\n" + sizes + COLUMNS + rows
    src.write_bytes(table.encode())
    check(cli, root, src, table.encode())
    src.write_bytes((table + rows.splitlines()[-1].replace("\t200\t", "\t201\t")).encode())
    check(cli, root, src, error="position out of bounds")
    print("Named and unnamed chromosome lengths, both column spellings, extra fields and bounds matched")
    if plain:
        return

    src = root / "joined.pairs.gz"
    data = (STANDARD + ROWS * 2048).encode()
    cut = data.index("雪".encode()) + 1
    joined = gzip.compress(data[:cut]) + gzip.compress(data[cut:])
    src.write_bytes(joined)
    check(cli, root, src, data)
    n = run(cli, "run", EXAMPLE, "--", src)
    if n != b"(4096, 2048, [ax, bx])\n":
        raise AssertionError(n)
    src.write_bytes(joined[:-1])
    check(cli, root, src, error="std::io::read_stream: gzip")
    print("4096 rows across gzip members preserved order and duplicates, late truncation rejected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--plain", action="store_true", help="only test the default provider")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as root:
        verify(args.cli.resolve(strict=True), Path(root), args.plain)


if __name__ == "__main__":
    main()
