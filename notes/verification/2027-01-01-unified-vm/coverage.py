"""Extract register-VM coverage programs and independent test expectations."""
import json
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
tests = root / "base-src/crates/yu-core/tests"
out = root / "coverage"
out.mkdir(exist_ok=True)


def write(name, source, expected):
    (out / f"{name}.yu").write_text(source)
    (out / f"{name}.out").write_text(json.loads(expected))


for name, file, start in [
    ("forward", "cps_runtime", "act ask:\n    our choose: bool -> int\nmy work() = ask::choose false * 10"),
    ("patch", "cps_runtime/references", 'my $doc = "abcd"'),
    ("sibling", "cps_runtime/direct", "my run a b = {\n    my left n"),
    ("step_fields", "cps_runtime/literal_rows", "my $n = 0\nmy $s = 0"),
    ("cast", "cps_runtime", "my f (n:float) = n\nmy g n: float = n"),
    ("not", "cps_runtime/members", "role Equal 't:\n    type effects"),
]:
    text = (tests / f"{file}.rs").read_text()
    pattern = r'r(#+)"(' + re.escape(start) + r'.*?)"\1,\s*("(?:[^"\\]|\\.)*")'
    [(_, src, expected)] = re.findall(pattern, text, re.S)
    write(name, src, expected)

for name, file, fixture in [
    ("gather_list_case", "cps_runtime", "ordinary-list-alternative-bindings"),
    ("case", "cps_runtime/patterns", "nested-tag-case"),
]:
    text = (tests / f"{file}.rs").read_text()
    path = f"fixtures/{fixture}.yu"
    pattern = r'include_str!\("(?:\.\./)?' + re.escape(path) + r'"\),\s*("(?:[^"\\]|\\.)*")'
    [expected] = re.findall(pattern, text)
    write(name, (tests / path).read_text(), expected)
