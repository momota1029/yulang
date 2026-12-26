"""Check complete stdout, stderr and exit status of two grouped file CLIs."""

import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[4]
EXAMPLE = ROOT / "examples/16_grouped_file.yu"
BLOCK = b"5,5000\n0,4999\n999,6000\n5,-5\n" * 8
NUMBER = b"expected a decimal integer\n"
KEY = b"key out of range\n"
PAIR = b"expected key,value\n"
UTF8 = b"unhandled std::io::file::io_err::failed\n"


def boundary(left, right):
    # Combine complete seven- and eight-byte rows to hit the read_chunk
    # boundary exactly, with at least 16 complete rows on either side.
    size = 65536 - len(left)
    short = -size % 8
    prefix = b"7,5000\n" * short + b"17,5000\n" * ((size - 7 * short) // 8)
    assert len(prefix + left) == 65536
    return prefix + left + right + BLOCK


def answer(data, sep=",", cutoff=5000, scalar=False, failed=False):
    groups = {}
    count = total = 0
    for line in data.decode().splitlines():
        k, v = map(int, line.split(sep))
        if v >= cutoff:
            n, s = groups.get(k, (0, 0))
            groups[k] = n + 1, s + v
            count += 1
            total += v
    lines = [str((k, *groups[k])) for k in sorted(groups)]
    result = (-1, -1) if failed else total if scalar else (count, total)
    return ("\n".join([*lines, str(result)]) + "\n").encode()


def cases():
    for name, data in [
        ("empty", b""),
        ("unterminated", BLOCK + b"999,7000"),
        ("crlf", BLOCK.replace(b"\n", b"\r\n")),
        ("signs", BLOCK + b"+5,+5000\n005,0005001\t \r\n"),
        ("filtered", b"1,-99999999999999999999999\n2,4999\n" * 16),
        ("value-promotion", BLOCK + b"5," + b"9" * 90 + b"\n" + BLOCK),
        ("group-overflow", BLOCK + b"5,9223372036854775807\n" + BLOCK),
        ("total-overflow", BLOCK + b"7,9223372036854775807\n" + BLOCK),
        ("delimiter-edge", boundary(b"999", b",6001\n")),
        ("integer-edge", boundary(b"5,50", b"01\n")),
        ("crlf-edge", boundary(b"5,5002\r", b"\n")),
        ("utf8-edge", boundary(b"5,5003\xe3", b"\x80\x80\n")),
        ("long-field", BLOCK + b"5,5004" + b" " * 131072 + b"\n" + BLOCK),
    ]:
        yield name, None, data, answer(data), b""

    for name, bad, err in [
        ("negative-key", b"-1,0\n", KEY),
        ("high-key", b"1000,4999\n", KEY),
        ("huge-key", b"9" * 60 + b",1\n", KEY),
        ("bad-key", "猫,5000\n".encode(), NUMBER),
        ("comma-in-grapheme", "4,\u03015000\n".encode(), PAIR),
        ("nul-byte", b"5,5000\0\n", NUMBER),
        ("leading-space", b" 5,5000\n", NUMBER),
        ("empty-value", b"999,\n", NUMBER),
        ("extra-field", b"5,5000,0\n", NUMBER),
        ("blank-line", b"\n", PAIR),
        ("value-before-key-check", b"1000,bad\n", NUMBER),
        ("key-before-later-field", b"-1,7\n14,bad\n", KEY),
        ("line-before-io", b"bad\n\xff", PAIR),
        ("io-before-partial-line", b"bad\xff\n", UTF8),
        ("truncated-utf8", b"1,5000\xe3\x80", UTF8),
    ]:
        data = BLOCK + bad + (b"" if name == "truncated-utf8" else BLOCK)
        yield name, None, data, b"", err

    # Keep the entire prefix in the unsigned scanner. In particular a
    # filtered row with a bad key must still run the original error arm.
    digits = b"5,5000\n0,4999\n999,6000\n" * 12
    yield "filtered-key", None, digits + b"1000,0\n", b"", KEY
    yield "filtered-key-precedence", None, digits + b"1000,bad\n", b"", NUMBER
    for name, end in [
        ("late-sign", b"+5,5001\n"),
        ("late-group-overflow", b"5,9223372036854775807\n"),
        ("late-total-overflow", b"2,9223372036854775807\n"),
    ]:
        data = digits + end + digits
        yield name, None, data, answer(data), b""

    source = EXAMPLE.read_text()
    upper = source.replace("value < 5000", "value > 9223372036854775807")
    data = digits + b"3,9223372036854775807\n"
    yield "upper-bound", upper, data, answer(data, cutoff=0), b""
    fold = "std::io::file::fold_lines path (0, 0) add"
    snapshot = source.replace("my totals =", "my saved = $groups\nmy totals =")
    yield "snapshot", snapshot + "\nsay saved[5]\n", BLOCK, answer(BLOCK) + b"(0, 0)\n", b""
    recover = source.replace(fold, f"""catch {fold}:
    std::io::file::io_err::failed (path,msg), _ -> (-1, -1)
    result -> result""")
    yield "caught-io", recover, BLOCK + b"5,5000\xff", answer(BLOCK, failed=True), b""
    loud = source.replace("my value = number",
                          "if key == 7: say $groups[5]\n            my value = number")
    yield "prefix", loud, BLOCK + b"7,bad\n" + BLOCK, b"(8, 40000)\n", NUMBER
    for name, sep in [("alternate", "|"), ("unicode-separator", "・")]:
        alt = source.replace('split_once ","', f'split_once "{sep}"')
        alt = alt.replace("value < 5000", "value < 17")
        data = (BLOCK + b"999,17\n2,16\n").replace(b",", sep.encode())
        yield name, alt, data, answer(data, sep, 17), b""
    scalar = source.replace("(count, sum)", "sum").replace("(count + 1, sum + value)", "sum + value")
    scalar = scalar.replace(fold, "std::io::file::fold_lines path 0 add")
    yield "scalar", scalar, BLOCK, answer(BLOCK, scalar=True), b""

    swapped = source.replace("number left", "number right.trim_end")
    swapped = swapped.replace("my value = number right.trim_end", "my value = number left")
    data = b"5000,5\r\n4999,0\r\n6000,999\r\n-5,5\r\n" * 8
    yield "swapped-fields", swapped, data, answer(BLOCK), b""
    yield "swapped-bad-key", swapped, data + b"-5,1000\r\n", b"", KEY

    multi = source.replace('split_once ","', 'split_once "::"')
    multi = multi.replace("value < 5000", "-7 > value")
    data = "2::-8\r\n3::-7\u3000\r\n7::+17\t\r\n1::-0\r\n".encode() * 8
    yield "reversed-threshold", multi, data, answer(data, "::", -7), b""
    yield "partial-separator", multi, data + b"2:81\r\n", b"", PAIR

    small = source.replace("0..<1000", "0..<8").replace("key > 999", "key > 7")
    data = BLOCK.replace(b"999,", b"7,")
    yield "small-table", small, data, answer(data), b""
    yield "small-table-limit", small, data + b"8,0\n", b"", KEY

    # Only change the subscript inside add. Print the actual slots as usual.
    reverse = source.replace("$groups[key]", "$groups[999 - key]", 1)
    reverse = reverse.replace("&groups[key]", "&groups[999 - key]")
    yield "reverse-slots", reverse, BLOCK, b"(0, 8, 48000)\n(994, 8, 40000)\n(16, 88000)\n", b""

    weighted = source.replace("(n + 1, total + value)", "(n + 2, total + value * 2)")
    weighted = weighted.replace("(count + 1, sum + value)", "(count + 3, sum - value)")
    weighted = weighted.replace(fold, fold.replace("(0, 0)", "(4, 123)"))
    yield "weighted", weighted, BLOCK, b"(5, 16, 80000)\n(999, 16, 96000)\n(52, -87877)\n", b""

    store = "&groups[key] = (n + 1, total + value)"
    twice = source.replace(store, store + """
                my (m, subtotal) = $groups[key]
                &groups[key] = (m + 1, subtotal + key)""")
    yield "two-stores", twice, BLOCK, b"(5, 16, 40040)\n(999, 16, 55992)\n(16, 88000)\n", b""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    args = parser.parse_args()
    binaries = (args.before.resolve(), args.after.resolve())
    with TemporaryDirectory(prefix="yu groups ") as tmp:
        path = Path(tmp) / "入力 data.csv"
        for name, source, data, out, err in cases():
            program = EXAMPLE
            if source is not None:
                program = Path(tmp) / f"{name}.yu"
                program.write_text(source)
            path.write_bytes(data)
            expected = (int(bool(err)), out, err)
            for binary in binaries:
                result = subprocess.run(
                    [binary, "run", program, "--", path], cwd=ROOT, capture_output=True,
                    stdin=subprocess.DEVNULL, timeout=30, env=dict(os.environ, YULANG_CACHE="off"),
                )
                actual = (result.returncode, result.stdout, result.stderr)
                if actual != expected:
                    raise ValueError(f"{name} {binary} got {actual!r}, expected {expected!r}")
            print(f"{name} ok", flush=True)


if __name__ == "__main__":
    main()
