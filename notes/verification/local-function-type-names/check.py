#!/usr/bin/env python3
"""Check written scalar input and output type names in ordinary local functions.

Run from the repository root with a release CLI:
    python3 notes/verification/local-function-type-names/check.py /path/to/yulang
Optional --before reproduces the earlier false acceptance or wrong diagnosis.
Compound parameter patterns, defaults and method signatures are not part of this check.
"""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
# Label, source, prior check/run result, required corrected unknown-name diagnosis.
CASES = [
    (
        'local named formal unknown',
        'our p()={my g(x:missing_type)=1;2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'local named formal invoked',
        'our p()={my g(x:missing_type)=1;g 41}\nsay: p()',
        [{'rc': 1, 'out': '', 'err': '<probe>:34..36: InconsistentTypes\n'}, {'rc': 1, 'out': '', 'err': '<probe>:34..36: InconsistentTypes\n'}],
        True,
    ),
    (
        'local discarded formal unknown',
        'our p()={my g(_:missing_type)=1;2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'local result unknown',
        'our p()={my g():missing_type=1;2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'local result invoked',
        'our p()={my g():missing_type=1;g()}\nsay: p()',
        [{'rc': 1, 'out': '', 'err': '<probe>:32..34: InconsistentTypes\n'}, {'rc': 1, 'out': '', 'err': '<probe>:32..34: InconsistentTypes\n'}],
        True,
    ),
    (
        'local grouped result unknown',
        'our p()={my g():((missing_type))=1;2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'local named known formal',
        'our p()={my g(x:int)=x+1;g 41}\nsay: p()',
        [{'rc': 0, 'out': 'p: () -> int\n', 'err': ''}, {'rc': 0, 'out': '42\n', 'err': ''}],
        False,
    ),
    (
        'local named known result',
        'our p()={my g():((int))=41;g()+1}\nsay: p()',
        [{'rc': 0, 'out': 'p: () -> int\n', 'err': ''}, {'rc': 0, 'out': '42\n', 'err': ''}],
        False,
    ),
    (
        'local named effect',
        'our p()={my g(_:int)={say 41;2};g 1}\nsay: p()',
        [{'rc': 0, 'out': 'p: () -> [out] int\n', 'err': ''}, {'rc': 0, 'out': '41\n2\n', 'err': ''}],
        False,
    ),
    (
        'local named lexical alias',
        'type scalar=bool\nmod m:\n    type scalar=int\n    pub p()={my g(x:scalar)=x+1;g 41}\nsay: m::p()',
        [{'rc': 0, 'out': 'm::p: () -> int\n', 'err': ''}, {'rc': 0, 'out': '42\n', 'err': ''}],
        False,
    ),
    (
        'local grouped formal unknown',
        'our p()={my g((_:list ((missing_type))))=1;2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'local list result unknown',
        'our p()={my g():list ((missing_type))=[1];2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'local array formal unknown',
        'our p()={my g(x:array ((missing_type)))=1;2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'local ML formal unknown',
        'our p()={my g (x:missing_type)=1;2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'local curried second formal unknown',
        'our p()={my g(x:int)(y:missing_type)=1;2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'root known formal',
        'our g(x:int)=x+1\nsay: g 41',
        [{'rc': 0, 'out': 'g: int -> int\n', 'err': ''}, {'rc': 0, 'out': '42\n', 'err': ''}],
        False,
    ),
    (
        'root unknown formal',
        'our g(x:missing_type)=1\nsay 3',
        [{'rc': 1, 'out': '', 'err': '<probe>:8..20: Unknown("missing_type")\n'}, {'rc': 1, 'out': '', 'err': '<probe>:8..20: Unknown("missing_type")\n'}],
        False,
    ),
    (
        'root unknown result',
        'our g():missing_type=1\nsay 3',
        [{'rc': 1, 'out': '', 'err': '<probe>:8..20: Unknown("missing_type")\n'}, {'rc': 1, 'out': '', 'err': '<probe>:8..20: Unknown("missing_type")\n'}],
        False,
    ),
    (
        'local known curried',
        'our p()={my g(x:int)(y:int)=x+y;g(40)(2)}\nsay: p()',
        [{'rc': 0, 'out': 'p: () -> int\n', 'err': ''}, {'rc': 0, 'out': '42\n', 'err': ''}],
        False,
    ),
    (
        'local wrong known return',
        'our p()={my g():int=true;g()}\nsay: p()',
        [{'rc': 1, 'out': '', 'err': 'type mismatch: bool is not int\nnote: expected type comes from this type annotation: int\n    <probe>:16..19\n    --> line 1, column 17\n    1 | our p()={my g():int=true;g()}\n      |                 ^^^\nnote: actual type comes from this expression: bool\n    <probe>:20..24\n    --> line 1, column 21\n    1 | our p()={my g():int=true;g()}\n      |                     ^^^^\n<probe>:20..24: InconsistentTypes\n'}, {'rc': 1, 'out': '', 'err': 'type mismatch: bool is not int\nnote: expected type comes from this type annotation: int\n    <probe>:16..19\n    --> line 1, column 17\n    1 | our p()={my g():int=true;g()}\n      |                 ^^^\nnote: actual type comes from this expression: bool\n    <probe>:20..24\n    --> line 1, column 21\n    1 | our p()={my g():int=true;g()}\n      |                     ^^^^\n<probe>:20..24: InconsistentTypes\n'}],
        False,
    ),
    (
        'local alias forward',
        'our p()={my g(x:later)=x+1;g 41}\ntype later=int\nsay: p()',
        [{'rc': 0, 'out': 'p: () -> int\n', 'err': ''}, {'rc': 0, 'out': '42\n', 'err': ''}],
        False,
    ),
    (
        'local header inside direct lambda body',
        'our p=\\()->{my g(x:missing_type)=1;2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
]


def call(binary, path, mode):
    args = [str(binary), "check", "--types-full", str(path)] if mode == "check" else [str(binary), str(path)]
    p = subprocess.run(args, cwd=ROOT, capture_output=True, text=True, timeout=30)
    return {"rc": p.returncode, "out": p.stdout, "err": p.stderr.replace(str(path), "<probe>")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda s: Path(s).resolve())
    parser.add_argument("--before", type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "probe.yu"
        for label, source, earlier, corrected in CASES:
            path.write_text(source, encoding="utf-8")
            current = [call(args.candidate, path, mode) for mode in ("check", "run")]
            if corrected:
                for result in current:
                    match = re.search(r':(\d+)\.\.(\d+): Unknown\("missing_type"\)(?:\n|$)', result["err"])
                    assert result["rc"] == 1 and not result["out"] and match, (label, result)
                    assert source.encode()[int(match[1]):int(match[2])] == b"missing_type", (label, result)
            else:
                assert current == earlier, (label, current)
            if args.before:
                before = [call(args.before, path, mode) for mode in ("check", "run")]
                assert before == earlier, (label, before)
            print(label, "PASS")
    print(f"{len(CASES)} cases passed.")


if __name__ == "__main__":
    main()
