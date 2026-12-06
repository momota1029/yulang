"""Verify only the public finite LED table translation against a pinned blob."""
from pathlib import Path
import hashlib
import re
import sys

rust = Path(sys.argv[1]).read_bytes()
lean = Path(__file__).with_name("OperatorRow662.lean").read_text()
pin = "74bd1cefd3df08c9d79ebf3eb9c38808b2af18aa"
got = hashlib.sha1(f"blob {len(rust)}\0".encode() + rust).hexdigest()
assert got == pin, (got, pin)
source = rust.decode()
a = re.search(r"const TABLE:[^=]+= \[(.*?)\n    \];", source, re.S).group(1)
b = re.search(r"def cells .*?:= #\[(.*?)\n\]", lean, re.S).group(1)
def rows(table):
    return [re.findall(r"[PISNX]", row)
            for row in re.findall(r"\[([PISNX ,]+)\]", table)]
assert rows(a) == rows(b) and len(rows(a)) == 16 and all(len(r) == 4 for r in rows(a))
led = source.split("fn judge_led(", 1)[1].split("fn judge_table(", 1)[0]
assert "kinds &= !(PREFIX | INFIX)" in led
assert "multiline_argument_kinds &= !PREFIX" in led
assert "judge_table(multiline_argument_kinds, pre_whitespace, post_whitespace)" in led
assert ".or_else(|| judge_table(kinds, pre_whitespace, post_whitespace))" in led
print("PASS pinned Rust 16 x 4 finite fixity table equals Lean transcription")
