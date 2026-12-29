"""Check lexical reference annotations against ordinary standard references."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("candidate", type=Path)
parser.add_argument("--before", type=Path)
parser.add_argument("--json", type=Path)
args = parser.parse_args()
env = {**os.environ, "YUAMI_CACHE": "off", "YUAMI_OFFLINE": "1"}
root = Path(__file__).resolve().parents[3]
fixture = (root / "crates/yu-core/tests/fixtures/lexical-reference-annotation.yu").read_text()
cases = [("local-and-standard", fixture, "local\nstart\n")]
local_scopes = [
    "struct ref 'e 'a { own: 'a }",
    "mod foreign:\n    pub struct ref 'e 'a { own: 'a }\nuse foreign::ref",
    "mod foreign:\n    pub struct ref 'e 'a { own: 'a }\nuse foreign::*",
    "mod foreign:\n    pub struct box 'e 'a { own: 'a }\nuse foreign::box as ref",
]
for i, scope in enumerate(local_scopes):
    cases.append((f"nominal-{i}", scope+'\nmy actual: ref int str = ref {own: "local"}\nsay: actual.own', "local\n"))
    for head, imported in (
        ("std::prelude::ref", ""),
        ("std::control::var::ref", ""),
        ("rtype", "\nuse std::prelude::ref as rtype"),
    ):
        cases.append((f"standard-{i}-{head}", scope+imported+
                      f'\n{{my $buffer = "start"; my r: {head} _ str = &buffer; say: r.get()}}', "start\n"))
for i, scope in enumerate(local_scopes+["type ref = int", "enum ref 'e 'a = own 'a"]):
    for final in ("say: actual.get()", "say 3"):
        cases.append((f"shadow-{i}-{final}", scope+'\nmy $s = "x"\nmy actual: ref _ str = &s\n'+final, None))
for head in ("ref", "std::prelude::ref", "std::control::var::ref", "absent::ref"):
    cases.append((head, f'{{my $buffer = "start"; my r: {head} _ str = &buffer; say: r.get()}}',
                  None if head == "absent::ref" else "start\n"))

for label, scope in (
    ("value-only", "my ref = 1"),
    ("effect-only", "act ref:\n    our get: () -> int"),
    ("unimported-nominal", "mod foreign:\n    pub struct ref 'e 'a { own: 'a }"),
):
    cases.append((label, scope+'\n{my $s = "x"; my actual: ref _ str = &s; say: actual.get()}', "x\n"))
cases.append(("bundled-reference", r'''struct ref 'e 'a { own: 'a }
my $doc = "one\ntwo"
my lines = std::text::str::line_view &doc
say ($doc)''', "one\ntwo\n"))
cases.append(("external-explicit-standard", "mod reader;\nstruct ref 'e 'a { own: 'a }\nsay: reader::read()", "x\n"))
cases.append(("external-inherited-nominal", "mod reader;\nstruct ref 'e 'a { own: 'a }\nsay: reader::read()", None))

def observe(exe, source, flags, label):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "main.yu"
        path.write_text(source+"\n")
        if source.startswith("mod reader;"):
            child = 'pub read() = {my $s = "x"; my actual: ref _ str = &s; actual.get()}\n'
            if label == 'external-explicit-standard':
                child = 'use std::prelude::ref as rtype\n' + child.replace('actual: ref ', 'actual: rtype ')
            (Path(tmp) / "reader.yu").write_text(child)
        q = subprocess.run([str(exe.resolve()), *flags, str(path)], cwd=tmp,
                           text=True, capture_output=True, timeout=30, env=env)
    return {"rc": q.returncode, "out": q.stdout, "err": q.stderr.replace(tmp+os.sep, "")}

rows = []
for label, source, expected in cases:
    for flags in (["check", "--types-full"], ["run"]):
        candidate = observe(args.candidate, source, flags, label)
        good = (candidate["rc"] != 0 and not candidate["out"] if expected is None
                else candidate["rc"] == 0 and (flags[0] == "check" or candidate["out"] == expected))
        row = {"label": label, "source": source, "flags": flags, "candidate": candidate, "pass": good}
        if args.before:
            row["base"] = observe(args.before, source, flags, label)
        rows.append(row)
        print("PASS" if good else "FAIL", label, flags, candidate)
if args.json:
    args.json.write_text(json.dumps(rows, ensure_ascii=False, indent=2))
raise SystemExit(0 if all(row["pass"] for row in rows) else 1)
