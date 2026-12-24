#!/usr/bin/env python3
"""Check local FASTQ conversions with synthetic records, optionally including SRA Toolkit."""

import argparse
import gzip
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from atomic_output import output_file

HERE = Path(__file__).resolve().parent
PAIR1 = b"@alpha/1\nACGT\n+\n!#I~\n"
PAIR2 = b"@alpha/2\nNN\n+\nI!\n"
PAIR3 = b"@beta/1\nNATG\n+\n@A+B\n"
PAIR4 = b"@beta/2\nTC\n+\n+@\n"
PAIRS = PAIR1 + PAIR2 + PAIR3 + PAIR4


def run(*args, error=None):
    result = subprocess.run(
        args, stdin=subprocess.DEVNULL, capture_output=True, timeout=120, check=False
    )
    message = result.stderr.decode("utf-8", errors="replace")
    if error is None:
        if result.returncode:
            raise AssertionError((args, message[:800]))
    elif result.returncode == 0 or error not in message or "Traceback" in message:
        raise AssertionError((args, result.returncode, message[:800]))
    return result.stdout


def compare(cli, source, expected=None, error=None, *, mate=None):
    destination = source.with_name("fresh.fastq")
    extra = ["--mate", mate] if mate is not None else []
    stdout = run(
        sys.executable, "-B", HERE / "to_fastq.py", "--cli", cli, *extra, source, destination,
        error=error,
    )
    if stdout or list(source.parent.glob("yulang-read-*")):
        raise AssertionError(("unexpected output or scratch directory", source))
    if error:
        if os.path.lexists(destination):
            raise AssertionError(("partial file published", source))
        return
    data = destination.read_bytes()
    if data != expected:
        raise AssertionError((source, len(data), data[:120], len(expected), expected[:120]))
    destination.unlink()


def check_pairs(cli, path):
    example = HERE.parents[1] / "examples/bioc/fastq/count_pairs.yu"
    result = run(cli, "run", example, "--", path.absolute())
    if result != b"(2, 8, 4)\n":
        raise AssertionError((path, result))


def plain(cli, root):
    plain = root / "-input with space.fq"
    plain.write_bytes(PAIRS)
    compare(cli, plain, PAIRS)
    check_pairs(cli, plain)
    # Newlines are normalized. Header text and score bytes are not trimmed.
    plain.write_bytes("@雪/1 note \r\nA\r\nC\r\n+雪/1\r\n@\r\n+".encode())
    compare(cli, plain, "@雪/1 note \nAC\n+雪/1\n@+\n".encode())
    plain.write_bytes(PAIRS + b"@third\nA\n+\n")
    compare(cli, plain, error="incomplete FASTQ record 5")

    existing = root / "existing.fastq"
    existing.write_bytes(b"previous")
    run(sys.executable, "-B", HERE / "to_fastq.py", "--cli", cli, plain, existing,
        error="output already exists")
    if existing.read_bytes() != b"previous":
        raise AssertionError("existing file changed")
    # The destination may also appear while decoding the input.
    late = root / "late.fastq"
    try:
        with output_file(late) as pending:
            pending.write_bytes(PAIRS)
            late.write_bytes(b"concurrent")
    except FileExistsError:
        pass
    else:
        raise AssertionError("published over a concurrent writer")
    if late.read_bytes() != b"concurrent" or pending.exists():
        raise AssertionError("did not clean up the failed publication")
    print("Plain FASTQ, wrapped CRLF, unterminated final line and no-overwrite checks matched")


def separate_files(cli, root, with_gzip):
    # Different line wraps and record sizes on each side. The first R2
    # header crosses a chunk inside a UTF-8 character. Its final record has
    # two physical lines that cannot fit in a single read.
    left, right = root / "左 reads.fq", root / "右 reads.fastq"
    first, second, expected = [], [], []
    names = ["r0", "星雲", "e\u0301", "雪❄", "🙂ir"]
    for i in range(1031):
        name = (names[i] if i < len(names) else f"r{i}").encode()
        for side, destination in ((1, first), (2, second)):
            suffix = f"/{side}" if i % 2 == 0 else f" {side}:N:0:0"
            title = b"@" + name + suffix.encode()
            if not i and side == 2:
                title += b" " * (65535 - len(title)) + "雪".encode()
            size = 13 + (i * (3 + side)) % 71
            if i == 1030 and side == 2:
                size = 70001
            text = b"N" * size
            scores = (b"@+~!" * size)[:size]
            newline = b"\r\n" if (i + side) % 3 == 0 else b"\n"
            if size == 70001:
                lines = (title, text, b"+", scores, b"")
            else:
                lines = (title, text[:side], text[side:], b"+", scores[:-5], scores[-5:], b"")
            destination.append(newline.join(lines))
            expected.append(b"\n".join((title, text, b"+", scores, b"")))
    a, b = b"".join(first), b"".join(second).rstrip(b"\r\n")
    normal = b"".join(expected)
    left.write_bytes(a)
    right.write_bytes(b)
    compare(cli, left, normal, mate=right)
    if with_gzip:
        r1, r2 = root / "reads R1.fq.gz", root / "reads R2.fq.gz"
        r1.write_bytes(gzip.compress(a))
        r2.write_bytes(gzip.compress(b[:65536]) + gzip.compress(b[65536:]))
        for x, y in [(r1, right), (left, r2), (r1, r2)]:
            compare(cli, x, normal, mate=y)
        # A corrupt trailer follows many valid pairs. No prefix is published.
        for path, data in [(r2, b), (r1, a)]:
            path.write_bytes(gzip.compress(data)[:-1])
            compare(cli, r1, error="std::io::read_stream: gzip", mate=r2)
            path.write_bytes(gzip.compress(data))

    left.write_bytes(b"")
    right.write_bytes(b"")
    compare(cli, left, b"", mate=right)
    for x, y, error in [
        (PAIR1 + PAIR3, PAIR2, "missing second FASTQ mate at pair 2"),
        (PAIR1, PAIR2 + PAIR4, "missing first FASTQ mate at pair 2"),
        (PAIR1 + PAIR3, PAIR2 + PAIR2, "different FASTQ pair IDs"),
        # Titles are verbatim. Never pair distinct identifiers by normalizing their spelling.
        ("@e\u0301/1\nN\n+\n!".encode(), "@é/2\nN\n+\n!".encode(), "different FASTQ pair IDs"),
        (PAIR1 + PAIR3, PAIR2 + PAIR4[:-3], "incomplete second FASTQ record 2"),
        (PAIR1, PAIR2 + b"\n", "expected FASTQ @ at record 2"),
        (PAIR1, PAIR1, "expected FASTQ mate 2"),
    ]:
        left.write_bytes(x)
        right.write_bytes(y)
        compare(cli, left, error=error, mate=right)
    right.unlink()
    compare(cli, left, error="expected a regular local file", mate=right)
    print("1,031 separate pairs matched with independent chunk boundaries and no partial publication")


def folded_records(cli, root, with_gzip):
    # Place a UTF-8 character across the first 64 KiB file boundary.
    # Vary both wrap widths independently of quality characters.
    source = []
    normal = []
    for i in range(257):
        name = f"r{i}"
        suffix = " " * 65532 + "雪" if i == 0 else "\tα trailing "
        title = name + suffix
        plus = ("", name, title)[i % 3]
        seq = ("N." * 129)[:i + 1]
        quality = "".join(chr(33 + ((j + i) % 94)) for j in range(len(seq)))
        data = ["@" + title, seq, "+" + plus, quality]
        normal.extend(data)
        for field, width in zip(data, [len(title) + 1, i % 29 + 1, len(plus) + 1, i % 31 + 1]):
            source.extend(field[k:k + width] for k in range(0, len(field), width))
    raw = "".join(line + ("\n" if j % 2 else "\r\n") for j, line in enumerate(source))
    raw = raw.rstrip("\r\n").encode()
    expected = ("\n".join(normal) + "\n").encode()
    path = root / "split.fq"
    path.write_bytes(raw)
    compare(cli, path, expected)
    if with_gzip:
        path = root / "split.fq.gz"
        path.write_bytes(b"".join(gzip.compress(raw[i:i + 4093]) for i in range(0, len(raw), 4093)))
        compare(cli, path, expected)
    print("257 mixed-length records matched with independent wraps and all 94 score bytes")


def compressed(cli, root):
    path = root / "joined.fastq.gz"
    # Separate chunks inside a UTF-8 code point and across CRLF.
    data = "@長/1\tpaired\r\nAC\r\n+長/1\r\n@+\r\n".encode() + PAIRS
    points = [0, 2, data.index(b"\n"), data.index(b"\n"), len(data)-1, len(data)]
    path.write_bytes(b"".join(gzip.compress(data[a:b]) for a,b in zip(points,points[1:])))
    compare(cli, path, data.replace(b"\r\n", b"\n"))
    path.write_bytes(gzip.compress(PAIR1 + PAIR2 + PAIR3) + gzip.compress(PAIR4))
    check_pairs(cli, path)
    path.write_bytes(gzip.compress(b""))
    compare(cli, path, b"")
    long_record = b"@read\n" + b"A"*70001 + b"\n+\n" + b"!"*70001 + b"\n"
    path.write_bytes(gzip.compress(long_record + PAIRS))
    compare(cli, path, long_record + PAIRS)
    damaged = bytearray(gzip.compress(PAIRS))
    damaged[-8] ^= 1
    for bad in [damaged, gzip.compress(PAIRS)[:-1], gzip.compress(PAIRS)+b"junk"]:
        path.write_bytes(bad)
        compare(cli, path, error="std::io::read_stream: gzip")
    path.write_bytes(gzip.compress(PAIRS + b"@bad\nX\n+\n!!\n"))
    compare(cli, path, error="too many FASTQ scores at record 5")
    print("Joined gzip members, long lines, empty input, CRC, truncation and bad final record checked")


def archives(cli, root):
    # Build both local archives from four artificial reads. No network access.
    (root / "left.fq").write_bytes(PAIR1 + PAIR3)
    (root / "right.fq").write_bytes(PAIR2 + PAIR4)
    for named in [True, False]:
        key = "named" if named else "anonymous"
        path = root / f"{key} pairs.sra"
        flags = [] if named else ["--no-readnames"]
        run("latf-load", "--quality", "PHRED_33", "--platform", "ILLUMINA",
            "--cache-size", "8", "--tmpfs", root, "--output", key, *flags,
            "left.fq", "right.fq")
        run("kar", "-c", path, "-d", key)
        expected = PAIRS if named else PAIRS.replace(b"alpha",b"1").replace(b"beta",b"2")
        compare(cli, path, expected)
        check_pairs(cli, path)
    path = root / "broken.sra"
    path.write_bytes(b"not an archive")
    compare(cli, path, error="fasterq-dump")
    print("SRA Toolkit matched four reads with stored and numeric names and rejected bad input")


def lengths(cli, root, with_sra):
    import h5py
    import numpy as np

    program = HERE.parents[1] / "examples/bioc/fastq/lengths_h5.yu"
    src = ["sample.fq", "second.fq.gz"]
    (root / src[0]).write_bytes(PAIRS)
    (root / src[1]).write_bytes(gzip.compress(PAIRS))
    if with_sra:
        src.append("named pairs.sra")
    src.append("empty.fq.gz")
    (root / src[-1]).write_bytes(gzip.compress(b""))
    result = root / "measurements.h5"
    run(cli, "run", program, "--", result, *src)
    with h5py.File(result) as h:
        rows, cols = (h[f".matrix_dimnames/{axis}"].asstr()[:].tolist() for axis in (1, 2))
        if rows != ["reads", "total_length", "max_length"] or cols != src:
            raise AssertionError((rows, cols))
        expected = np.array([[4, 12, 4]] * (len(src) - 1) + [[0, 0, 0]], dtype=np.float64).T
        bits = expected.view(np.uint64)
        bits[-1, -1] = 0x7FF00000000007A2  # R NA, undefined maximum of an empty input
        np.testing.assert_array_equal(h["matrix"][:].view(np.uint64), bits)
    late = root / "late.fq.gz"
    late.write_bytes(gzip.compress(PAIRS)[:-1])
    bad = root / "incomplete.h5"
    before = set(root.iterdir())
    saved = result.read_bytes()
    run(cli, "run", program, "--", result, src[0], error="output already exists")
    if result.read_bytes() != saved:
        raise AssertionError("existing HDF5 table changed")
    run(cli, "run", program, "--", bad, src[0], src[0], error="duplicate identifier")
    run(cli, "run", program, "--", bad, src[0], late, error="std::io::read_stream: gzip")
    if set(root.iterdir()) != before:
        raise AssertionError("incomplete HDF5 table left on disk")
    print("HDF5 labels, streamed lengths, R NA and rollback on a bad second sample matched")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--sra", action="store_true", help="also require latf-load, kar and fasterq-dump")
    parser.add_argument("--hdf5", action="store_true", help="also require the HDF5 provider, h5py and NumPy")
    parser.add_argument("--plain", action="store_true", help="only test plain files on a standard build")
    args = parser.parse_args()
    if args.plain and (args.sra or args.hdf5):
        parser.error("--plain does not exercise the SRA or HDF5 providers")
    cli = args.cli.resolve(strict=True)
    previous = Path.cwd()
    with tempfile.TemporaryDirectory(prefix="yu-fastq-") as folder:
        root = Path(folder).resolve()
        try:
            os.chdir(root)
            settings = root / "user-settings.mkfg"
            settings.write_text('/repository/remote/disabled = "true"\n', encoding="utf-8")
            os.environ.update(HOME=str(root), TMPDIR=str(root), NCBI_SETTINGS=str(settings))
            plain(cli, root)
            separate_files(cli, root, not args.plain)
            folded_records(cli, root, not args.plain)
            if not args.plain:
                compressed(cli, root)
            if args.sra:
                archives(cli, root)
            if args.hdf5:
                lengths(cli, root, args.sra)
        finally:
            os.chdir(previous)


if __name__ == "__main__":
    main()
