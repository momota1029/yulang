"""Check mixed delimited tables, numeric columns and factors on two Yulang CLIs."""

import argparse
from decimal import Decimal
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[5]
IMPORTS = "use std::stats::table::*\nuse std::stats::group::*\n"


def table(text, sep=","):
    def literal(s):
        return json.dumps(s, ensure_ascii=False).replace(r'\"', r'\u{22}')
    return f"my t = delimited {literal(sep)} {literal(text)}\n"


def show(xs):
    return "[" + ", ".join(map(str, xs)) + "]\n"


def number(s):
    # Yulang prints every decimal place of the rounded binary64 value.
    digits = format(Decimal.from_float(float(s)), "f")
    return digits if "." in digits else digits + ".0"


def cases():
    for name, sep, text, out in [
        ("bom-trim", ",", "\ufeff k , x \r\n  \r\n　猫 , 42　\r\n,\r\n", "[[k, x], [猫, 42], [, ]]"),
        ("blank-tabs", "\t", "k\tx\n \n\t\n \t \n", "[[k, x], [, ], [, ]]"),
        ("unicode", "・", "k・x\n犬・\n・あ", "[[k, x], [犬, ], [, あ]]"),
        ("combined", "e\u0301", "ke\u0301x\n🔑e\u0301猫", "[[k, x], [🔑, 猫]]"),
        ("bare-cr", ",", "k,x\na\rb,1\r\n", "[[k, x], [a\rb, 1]]"),
        ("joined-before-split", ",", "k,x\n \u0301a,7\nx,\u0301b,2", "[[k, x], [ \u0301a, 7], [x,\u0301b, 2]]"),
        ("multi", "::", "k::x::y\n1::::2\n::3::", "[[k, x, y], [1, , 2], [, 3, ]]"),
        ("quoted", ",", 'k,x\r\n" a,b ","a""b"\r\n"犬\r\n猫", 2', '[[k, x], [ a,b , a"b], [犬\r\n猫, 2]]'),
    ]:
        yield name, table(text, sep) + "say t", out + "\n", ""

    wide = ",".join(f"列{i}" for i in range(20))
    for name, sep, text, reason in [
        ("invalid-separator", "", 'a"b', "invalid field separator"),
        ("empty", ",", " \r\n\n", "missing column names"),
        ("wide-duplicate", ",", f"x,x,,{wide}\n1", "duplicate column name"),
        ("wide-empty", ",", f"x,,x,{wide}", "empty column name"),
        ("short-row", ",", "k,x\n\n1,2\n3\n4,5,6", "ragged table at row 2"),
        ("long-row", ",", "k,x\n1,2,\n3", "ragged table at row 1"),
        ("joined-comma", ",", "k,x\n1,\u03012", "ragged table at row 1"),
        ("quoted-unicode", "・", 'k・x\n"猫"・2', "quoted fields need a single ASCII separator"),
        ("quote-in-field", ",", 'k,x\n犬,1"2', "quote inside unquoted field"),
        ("after-quote", ",", 'k,x\n"猫" ,1', "unexpected character after quote"),
        ("quote-before-header", ",", 'k,k\n1\n"abc', "unterminated quoted field"),
    ]:
        yield name, table(text, sep) + "say t", "", f"stats: {reason}\n"

    for name, keys in [
        ("no-keys", []),
        ("repeated", ["é", "e\u0301", "犬", "", "NA", "👩‍🔬", "犬", "é"] * 16),
        ("distinct", [f"観測{i}q" for i in reversed(range(128))]),
    ]:
        source = table("k,x\n" + "".join(f"{key},1\n" for key in keys))
        source += 'my f = factor: column "k" t\nsay f.levels\nsay f.codes'
        levels = list(dict.fromkeys(keys))
        yield name, source, show(levels) + show(levels.index(k) for k in keys), ""

    numeric = 'my col = numeric_column "x" t\nsay col.values\nsay col.present'
    required = 'say: required_column "x" t'
    # Exercise entire groups of four short fields, then each possible
    # tail. The first field ends before byte eight on the first row.
    batch = ["-0", ".1", "+.125", "12345678", "2.", "-42.50", "0007", ".0000001"] * 64
    for n in range(4):
        fields = batch + ["3", "1e-3", "123456789"][:n]
        source = table("x,k\n" + "\n".join(f"{s},9+.99" for s in fields))
        yield f"projected-batch-{n}", source + required, show(map(number, fields)), ""

    for lane in range(4):
        fields = batch + ["2.5"] * lane + ["1..5"] + ["2.5"] * (3 - lane) + ["NA", "bad"]
        source = table("k,x\n" + "\n".join(f"9+.99,{s}" for s in fields))
        yield f"invalid-lane-{lane}", source + required, "", (
            f"stats: invalid number in x at row {len(batch) + lane + 1}\n"
        )

    prefix = ["0.125", "3", "-6.25", "012.5"] * 16
    for name, fields in [
        ("header-only", []),
        ("missing", ["", "NA", "0", "-0", "3.25", "NA", ""]),
        ("signs", ["-0", "-0.0", "-0e+18", "-.0e-18", "-1e-400", "1e-400", "+0"]),
        ("scientific", ["+.5E+2", "-1.", "6.25e-1", ".125", "+00.050", "1E-0003"]),
        # Exercise the last accepted significands, positive and negative
        # exponents and both spellings of signed numeric input.
        ("rounded-batch", [f"{n}e{e}" for n in ("-9007199254740991", "9007199254740992",
                                               "+17", "1000000000000001", "-0")
                           for e in range(-22, 23)]),
        ("late-rounding", prefix + ["9007199254740993", "4e-324", "0." + "1" * 1022]),
    ]:
        source = table("k,x\n" + "".join(f"猫,{s}\r\n" for s in fields))
        mask = [s not in ("", "NA") for s in fields]
        values = show(number(s) if ok else "0.0" for s, ok in zip(fields, mask))
        out = values + show(str(ok).lower() for ok in mask)
        if all(mask):
            yield name, source + numeric + "\n" + required, out + values, ""
        else:
            yield name, source + numeric, out, ""
            yield "required-missing", source + required, "", "stats: missing value in x\n"

    start = "k,x\n" + "".join(f"a,{s}\n" for s in prefix)
    for name, bad in [
        ("overflow", "1e309"), ("long", "0." + "1" * 1023), ("nan", "NaN"),
        ("exponent-limit", "0e1025"), ("empty-exponent", "1e+"), ("two-signs", "--1"),
        ("quoted-space", '" 1 "'), ("lowercase-na", "na"), ("grapheme-dot", "1.\u03012"),
    ]:
        source = table(start + f"b,{bad}\nc,NA\nd,bad\n")
        yield name, source + numeric, "", f"stats: invalid number in x at row {len(prefix)+1}\n"
    source = table("k,x\n犬,NA\n\n猫,bad\n犬,NaN\n")
    yield "invalid-before-missing", source + required, "", "stats: invalid number in x at row 2\n"
    yield "missing-column", table("k,y\n1,bad\n") + required, "", "stats: unknown column x\n"

    # Delimited validates the entire table before any later effect or lookup.
    for name, text, use, reason in [
        ("header-before-use", "x,x\n1\n", "say: builtin::length t", "duplicate column name"),
        ("width-before-number", "k,x\na,bad\n\n \t\nb,1,2", required, "ragged table at row 2"),
        ("width-before-name", "k,y\na,2\nb", required, "ragged table at row 2"),
    ]:
        yield name, table(text) + 'say "parsed"\n' + use, "", f"stats: {reason}\n"

    # Named projection accepts a user-built list with duplicate names or
    # unequal widths if the selected cell exists. Indexed projection validates.
    for name, literal, err in [
        ("no-rows", "[]", "stats: missing column names"),
        ("empty-name-row", "[[]]", "stats: unknown column x"),
        ("empty-data-row", '[["x"],[]]', "index 0 out of bounds for length 0"),
    ]:
        yield name, f'say: column "x" {literal}', "", err + "\n"
    dup = 'my t = [["x","x"],["ignored","2"]]\n'
    yield "last-name", dup + required, "[2.0]\n", ""
    yield "indexed-duplicate", dup + "say: column_at 0 t", "", "stats: duplicate column name\n"
    sliced = """my trim row = case row:
    [_,..inner,_] -> inner
    _ -> []
my t = [["x","k","x","x"],["bad","A","1.50","bad"]].map trim
say: required_column_at 1 t"""
    yield "indexed-row-slices", sliced, "[1.5]\n", ""
    ragged = """my rows = [[],["k","x"],["a","bad"],["b"],[]]
my t = case rows:
    [_,..inside,_] -> inside
    _ -> []
"""
    yield "ragged-slice", ragged + 'say: column "k" t', "[a, b]\n", ""
    yield "bounds-before-parse", ragged + required, "", "index 1 out of bounds for length 1\n"
    yield "width-before-index", ragged + "say: column_at 2 t", "", "stats: ragged table at row 2\n"

    source = table("k,x\nx,y\n1,2\n3,4\n5,6") + """my mid = case t:
    [_,..inside,_] -> inside
    _ -> []
say: column "x" mid
say: required_column_at 1 mid"""
    yield "visible-header", source, "[1, 3]\n[2.0, 4.0]\n", ""

    source = table("k,x,y\n猫,001.00,bad\n\n犬,-0,NA") + """my raw = column "x" t
say: required_column_at 1 t
my $copy = t
&copy[1] = ["鳥","8","0"]
say: column "x" $copy
say raw
say: column "x" t
say t[1]"""
    out = "[1.0, -0.0]\n[8, -0]\n[001.00, -0]\n[001.00, -0]\n[猫, 001.00, bad]\n"
    yield "projection-snapshot", source, out, ""

    # Demand each private operation at a user site with both libraries in scope.
    source = table("k,x\na,1") + 'my f = factor: column "k" t\nmy col = numeric_column "x" t\n'
    for op, args in [
        ("str_levels", '["a"]'), ("str_numbers", '["1"]'), ("str_cells", '"a,1" ","'),
        ("str_required", '["1"]'), ("str_rows", '"a,1" ","'), ("str_project", "1 t"),
    ]:
        yield op, source + f"say: builtin::{op} {args}", "", None


def run(binary, *args):
    result = subprocess.run(
        [binary, "run", *args], cwd=ROOT, capture_output=True,
        stdin=subprocess.DEVNULL, timeout=30, env=dict(os.environ, YULANG_CACHE="off"),
    )
    return result.returncode, result.stdout, result.stderr


def check_sales(before, after):
    # Keep the multiply and add separate. The second product for "X"
    # rounds to 2**54 before cancellation; a fused operation gives -1.
    rows = [
        ("猫", "0.1", "0.3"), ("X", "-134217728", "134217728"),
        ("", ".2", "3"), ("猫", "-.4", "1.2e-1"), ("NA", "7", "-0"),
        ("X", "134217729", "134217727"), ("猫", "+.5", "0.7"), ("", "2", "3.1"),
    ]
    check_file(before, after, "rounded-sales", rows)

    # More short names than direct slots. Repeat in both directions,
    # mixing in a long key, empty fields, blank lines and a final tail.
    keys = [f"item-{i}" for i in range(5000)] + ["", "key-longer-than-sixteen"]
    rows = [(key, price, units) for order, price, units in [
        (keys, "+.1", "-2.50"), (reversed(keys), "-.5", "7."), (keys, "2e-1", "3")
    ] for key in order]
    check_file(before, after, "many-keys", rows, newline="\r\n \t\r\n", end="")

    # A regular column with outliers between the sampled positions.
    # Check new codes across both dictionaries and repeated exceptions.
    keys = [f"section-{(i * 31) % 1000:03}" for i in range(16384)]
    for i, key in enumerate(["Section-031", "section-?62", "", "section-0", "section-000-extra"]):
        keys[i + 65] = keys[-i - 1] = key
    check_file(before, after, "outlier-keys", [(key, "1.5", "2.25") for key in keys], end="")

    # Exercise plain adjacent boundaries through the file host, just
    # below and on either side of its direct-read threshold. Include
    # empty keys and signs next to the final unterminated field.
    prefix = [("a9", "-0.125", "+.375"), ("", "1.2e-3", "12345678")] * 1900
    used = len("shop,price,units\n") + sum(len(",".join(row)) + 1 for row in prefix)
    assert used + len(",12,-0") < 65535
    for size in (65535, 65536, 65537):
        tail = ("x" * (size - used - len(",12,-0")), "12", "-0")
        check_file(before, after, f"plain-{size}", [*prefix, tail], end="")
    check_file(before, after, "late-unicode", [*prefix, *prefix, ("猫", "1.25", "2")])

    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "invalid.csv"
        source = Path(__file__).with_name("table.yu").resolve()
        for name, end in [("invalid-utf8", b"a,\xf0\x9f"), ("irregular-width", b"a,2")]:
            path.write_bytes(b"shop,price,units\n" + b"a,1,2\n" * 11000 + end)
            old = run(before, source, "--", path)
            if old[0] != 1 or old[1] or not old[2] or run(after, source, "--", path) != old:
                raise ValueError(f"{name} expected matching errors, before={old!r}")
            print(f"{name} ok", flush=True)


def check_file(before, after, case, rows, newline="\n", end="\n"):
    groups = {}
    for key, price, units in rows:
        n, qty, total = groups.get(key, (0, 0.0, 0.0))
        product = float(price) * float(units)
        groups[key] = n + 1, qty + float(units), total + product
    expected = "".join(f"({key}, {n}, {number(qty)}, {number(total)})\n"
                       for key, (n, qty, total) in groups.items()).encode()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "sales.csv"
        lines = ["shop,price,units", *(f"{key},{price},{units}" for key, price, units in rows)]
        path.write_bytes((newline.join(lines) + end).encode("utf-8"))
        for binary in (before, after):
            actual = run(binary, Path(__file__).with_name("table.yu").resolve(), "--", path)
            if actual != (0, expected, b""):
                status, out, err = actual
                i = next((i for i, (a, b) in enumerate(zip(out, expected)) if a != b),
                         min(len(out), len(expected)))
                raise ValueError(f"{case} {binary} exit={status} stderr={err[:512]!r} "
                                 f"byte {i}: got {out[i:i+128]!r}, expected {expected[i:i+128]!r}")
    print(f"{case} ok", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    args = parser.parse_args()
    before, after = args.before.resolve(), args.after.resolve()
    check_sales(before, after)
    for name, source, out, err in cases():
        old = run(before, "-e", IMPORTS + source)
        if err is None:
            if old[:2] != (1, b"") or not old[2].startswith(b"<eval>.yu:"):
                raise ValueError(f"{name} expected a compiler error, got {old!r}")
        else:
            expected = (int(bool(err)), out.encode(), err.encode())
            if old != expected:
                raise ValueError(f"{name} {before} got {old!r}, expected {expected!r}")
        new = run(after, "-e", IMPORTS + source)
        if new != old:
            raise ValueError(f"{name} {after} got {new!r}, expected {old!r}")
        print(f"{name} ok", flush=True)


if __name__ == "__main__":
    main()
