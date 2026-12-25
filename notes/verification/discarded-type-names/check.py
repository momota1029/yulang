#!/usr/bin/env python3
"""Check written scalar type names in unused ordinary value and lambda bindings.

Run from the repository root with a release CLI:
    python3 notes/verification/discarded-type-names/check.py /path/to/yulang
The optional --before CLI reproduces the prior false acceptance or diagnosis.
This checks names only, not all compound patterns or runtime type constraints.
"""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
# Label, source, earlier check/run result, corrected unknown-name diagnosis.
CASES = [
    (
        'discarded local direct',
        'our p()={my _:missing_type=1;2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'discarded local invoked',
        'our p()={my _:missing_type=1;2}\nsay: p()',
        [{'rc': 1, 'out': '', 'err': '<probe>:27..28: InconsistentTypes\n'}, {'rc': 1, 'out': '', 'err': '<probe>:27..28: InconsistentTypes\n'}],
        True,
    ),
    (
        'named local control',
        'our p()={my n:missing_type=1;2}\nsay 3',
        [{'rc': 1, 'out': '', 'err': '<probe>:14..26: Unknown("missing_type")\n'}, {'rc': 1, 'out': '', 'err': '<probe>:14..26: Unknown("missing_type")\n'}],
        False,
    ),
    (
        'discarded nested formal',
        'our p()={my f=\\(_:missing_type)->1;2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'discarded nested formal invoked',
        'our p()={my f=\\(_:missing_type)->1;f 41}\nsay: p()',
        [{'rc': 1, 'out': '', 'err': '<probe>:37..39: InconsistentTypes\n'}, {'rc': 1, 'out': '', 'err': '<probe>:37..39: InconsistentTypes\n'}],
        True,
    ),
    (
        'named nested formal control',
        'our p()={my f=\\(n:missing_type)->1;2}\nsay 3',
        [{'rc': 1, 'out': '', 'err': '<probe>:18..30: Unknown("missing_type")\n'}, {'rc': 1, 'out': '', 'err': '<probe>:18..30: Unknown("missing_type")\n'}],
        False,
    ),
    (
        'discarded direct lambda body',
        'our p=\\()->{my _:((missing_type))=1;2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'discarded grouped local',
        'our p()={my (_:missing_type)=1;2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'named grouped local',
        'our p()={my (n:missing_type)=1;2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'nested formal grouped',
        'our p()={my f=\\((_:list ((missing_type))))->1;2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'root function formal',
        'our p(_:missing_type)=1\nsay 3',
        [{'rc': 1, 'out': '', 'err': '<probe>:8..20: Unknown("missing_type")\n'}, {'rc': 1, 'out': '', 'err': '<probe>:8..20: Unknown("missing_type")\n'}],
        False,
    ),
    (
        'root lambda formal',
        'our p=\\(_:missing_type)->1\nsay 3',
        [{'rc': 1, 'out': '', 'err': '<probe>:10..22: Unknown("missing_type")\n'}, {'rc': 1, 'out': '', 'err': '<probe>:10..22: Unknown("missing_type")\n'}],
        False,
    ),
    (
        'known local effects',
        'our p()={my _:int={say 41;1};2}\nsay: p()',
        [{'rc': 0, 'out': 'p: () -> [out] int\n', 'err': ''}, {'rc': 0, 'out': '41\n2\n', 'err': ''}],
        False,
    ),
    (
        'known nested formal',
        'our p()={my f=\\(_:int)->1;f 41}\nsay: p()',
        [{'rc': 0, 'out': 'p: () -> int\n', 'err': ''}, {'rc': 0, 'out': '1\n', 'err': ''}],
        False,
    ),
    (
        'known grouped local',
        'our p()={my (_:int)=1;2}\nsay: p()',
        [{'rc': 0, 'out': 'p: () -> int\n', 'err': ''}, {'rc': 0, 'out': '2\n', 'err': ''}],
        False,
    ),
    (
        'known tuple local',
        'our p()={my (_:int,x)=(1,2);x}\nsay: p()',
        [{'rc': 0, 'out': 'p: () -> int\n', 'err': ''}, {'rc': 0, 'out': '2\n', 'err': ''}],
        False,
    ),
    (
        'bad local value',
        'our p()={my _:int=true;2}\nsay 3',
        [{'rc': 1, 'out': '', 'err': 'type mismatch: bool is not int\nnote: expected type comes from this type annotation: int\n    <probe>:14..17\n    --> line 1, column 15\n    1 | our p()={my _:int=true;2}\n      |               ^^^\nnote: actual type comes from this expression: bool\n    <probe>:18..22\n    --> line 1, column 19\n    1 | our p()={my _:int=true;2}\n      |                   ^^^^\n<probe>:8..25: InconsistentTypes\n'}, {'rc': 1, 'out': '', 'err': 'type mismatch: bool is not int\nnote: expected type comes from this type annotation: int\n    <probe>:14..17\n    --> line 1, column 15\n    1 | our p()={my _:int=true;2}\n      |               ^^^\nnote: actual type comes from this expression: bool\n    <probe>:18..22\n    --> line 1, column 19\n    1 | our p()={my _:int=true;2}\n      |                   ^^^^\n<probe>:8..25: InconsistentTypes\n'}],
        False,
    ),
    (
        'value wrong invoked',
        'our p()={my f=\\(_:int)->1;f true}\nsay: p()',
        [{'rc': 1, 'out': '', 'err': 'type mismatch: bool is not int\nnote: expected type comes from this type annotation: int\n    <probe>:18..21\n    --> line 1, column 19\n    1 | our p()={my f=\\(_:int)->1;f true}\n      |                   ^^^\nnote: actual type comes from this expression: bool\n    <probe>:28..32\n    --> line 1, column 29\n    1 | our p()={my f=\\(_:int)->1;f true}\n      |                             ^^^^\nnote: this callee requires an argument compatible with `int`\n    <probe>:26..27\n    --> line 1, column 27\n    1 | our p()={my f=\\(_:int)->1;f true}\n      |                           ^\n<probe>:8..33: InconsistentTypes\n'}, {'rc': 1, 'out': '', 'err': 'type mismatch: bool is not int\nnote: expected type comes from this type annotation: int\n    <probe>:18..21\n    --> line 1, column 19\n    1 | our p()={my f=\\(_:int)->1;f true}\n      |                   ^^^\nnote: actual type comes from this expression: bool\n    <probe>:28..32\n    --> line 1, column 29\n    1 | our p()={my f=\\(_:int)->1;f true}\n      |                             ^^^^\nnote: this callee requires an argument compatible with `int`\n    <probe>:26..27\n    --> line 1, column 27\n    1 | our p()={my f=\\(_:int)->1;f true}\n      |                           ^\n<probe>:8..33: InconsistentTypes\n'}],
        False,
    ),
    (
        'known type hole',
        'our p()={my _:_=1;2}\nsay: p()',
        [{'rc': 0, 'out': 'p: () -> int\n', 'err': ''}, {'rc': 0, 'out': '2\n', 'err': ''}],
        False,
    ),
    (
        'known grouped named use',
        'our p()={my (n:int)=41;n+1}\nsay: p()',
        [{'rc': 0, 'out': 'p: () -> int\n', 'err': ''}, {'rc': 0, 'out': '42\n', 'err': ''}],
        False,
    ),
    (
        'known grouped scoped alias',
        'type scalar=bool\nmod m:\n    type scalar=int\n    pub p()={my (n:scalar)=41;n+1}\nsay: m::p()',
        [{'rc': 0, 'out': 'm::p: () -> int\n', 'err': ''}, {'rc': 0, 'out': '42\n', 'err': ''}],
        False,
    ),
    (
        'known discard alias',
        'type scalar=int\nour p()={my (_:scalar)=41;42}\nsay: p()',
        [{'rc': 0, 'out': 'p: () -> int\n', 'err': ''}, {'rc': 0, 'out': '42\n', 'err': ''}],
        False,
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
