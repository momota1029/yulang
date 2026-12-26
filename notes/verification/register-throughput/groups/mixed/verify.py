"""Check mixed delimited tables, numeric columns and factors on two Yulang CLIs."""

import argparse
from decimal import Decimal
import json
import os
from pathlib import Path
import subprocess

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

    # Demand each private operation at a user site with both libraries in scope.
    source = table("k,x\na,1") + 'my f = factor: column "k" t\nmy col = numeric_column "x" t\n'
    for op, args in [("str_levels", '["a"]'), ("str_numbers", '["1"]'), ("str_cells", '"a,1" ","')]:
        yield op, source + f"say: builtin::{op} {args}", "", None


def run(binary, source):
    result = subprocess.run(
        [binary, "run", "-e", IMPORTS + source], cwd=ROOT, capture_output=True,
        stdin=subprocess.DEVNULL, timeout=30, env=dict(os.environ, YULANG_CACHE="off"),
    )
    return result.returncode, result.stdout, result.stderr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    args = parser.parse_args()
    before, after = args.before.resolve(), args.after.resolve()
    for name, source, out, err in cases():
        old = run(before, source)
        if err is None:
            if old[:2] != (1, b"") or not old[2].startswith(b"<eval>.yu:"):
                raise ValueError(f"{name} expected a compiler error, got {old!r}")
        else:
            expected = (int(bool(err)), out.encode(), err.encode())
            if old != expected:
                raise ValueError(f"{name} {before} got {old!r}, expected {expected!r}")
        new = run(after, source)
        if new != old:
            raise ValueError(f"{name} {after} got {new!r}, expected {old!r}")
        print(f"{name} ok", flush=True)


if __name__ == "__main__":
    main()
