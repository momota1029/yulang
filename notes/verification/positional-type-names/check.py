#!/usr/bin/env python3
"""Check written type names of ordinary positional binder trees.

Run from the repository root with a release CLI:
    python3 notes/verification/positional-type-names/check.py /path/to/yulang
Optional --before compares recorded earlier outputs and is required for
the opened-constructor exclusion controls, whose earlier outputs are not pinned.
Only ordinary named/discarded tuple leaves are corrected; other pattern
families and the existing value, type-check and coverage rules are unchanged.
"""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
# Label, source, earlier check/run outputs (where measured), corrected leaf.
CASES = [
    (
        'tuple discarded unknown',
        'our p()={my (_:missing_type,x)=(1,2);x}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'tuple named unknown',
        'our p()={my (u:missing_type,x)=(1,2);x}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'tuple named invoked',
        'our p()={my (u:missing_type,x)=(1,2);x}\nsay: p()',
        [{'rc': 1, 'out': '', 'err': '<probe>:31..36: InconsistentTypes\n'}, {'rc': 1, 'out': '', 'err': '<probe>:31..36: InconsistentTypes\n'}],
        True,
    ),
    (
        'nested tuple unknown',
        'our p()={my ((u:missing_type,x),y)=((1,2),3);x+y}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'singleton tuple unknown',
        'our p()={my (_:missing_type,)=(1,);2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'local tuple lambda parameter unknown',
        'our p()={my f=\\((_:missing_type,x))->x;2}\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'root tuple lambda parameter unknown',
        'our p=\\((_:missing_type,x))->x\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'root tuple named parameter unknown',
        'our p((_:missing_type,x))=x\nsay 3',
        [{'rc': 0, 'out': 'p: …\n', 'err': ''}, {'rc': 0, 'out': '3\n', 'err': ''}],
        True,
    ),
    (
        'known tuple named',
        'our p()={my (u:int,x)=(41,1);u+x}\nsay: p()',
        [{'rc': 0, 'out': 'p: () -> int\n', 'err': ''}, {'rc': 0, 'out': '42\n', 'err': ''}],
        False,
    ),
    (
        'known nested tuple name',
        'our p()={my ((u:int,x),y)=((40,1),1);u+x+y}\nsay: p()',
        [{'rc': 0, 'out': 'p: () -> int\n', 'err': ''}, {'rc': 0, 'out': '42\n', 'err': ''}],
        False,
    ),
    (
        'known tuple discarded effects',
        'our p()={my (_:int,x)=({say 41;1},2);x}\nsay: p()',
        [{'rc': 0, 'out': 'p: () -> [out] int\n', 'err': ''}, {'rc': 0, 'out': '41\n2\n', 'err': ''}],
        False,
    ),
    (
        'known singleton tuple',
        'our p()={my (_:int,)=(1,);2}\nsay: p()',
        [{'rc': 0, 'out': 'p: () -> int\n', 'err': ''}, {'rc': 0, 'out': '2\n', 'err': ''}],
        False,
    ),
    (
        'known tuple lambda',
        'our p()={my f=\\((_:int,x))->x;f(1,2)}\nsay: p()',
        [{'rc': 1, 'out': '', 'err': '<probe>:8..37: InconsistentTypes\n'}, {'rc': 1, 'out': '', 'err': '<probe>:8..37: InconsistentTypes\n'}],
        False,
    ),
    (
        'tuple bad known type',
        'our p()={my (_:int,x)=(true,2);x}\nsay 3',
        [{'rc': 1, 'out': '', 'err': 'type mismatch: bool is not int\nnote: expected type comes from this type annotation: int\n    <probe>:15..18\n    --> line 1, column 16\n    1 | our p()={my (_:int,x)=(true,2);x}\n      |                ^^^\nnote: actual type comes from this expression: bool\n    <probe>:23..27\n    --> line 1, column 24\n    1 | our p()={my (_:int,x)=(true,2);x}\n      |                        ^^^^\n<probe>:8..33: InconsistentTypes\n'}, {'rc': 1, 'out': '', 'err': 'type mismatch: bool is not int\nnote: expected type comes from this type annotation: int\n    <probe>:15..18\n    --> line 1, column 16\n    1 | our p()={my (_:int,x)=(true,2);x}\n      |                ^^^\nnote: actual type comes from this expression: bool\n    <probe>:23..27\n    --> line 1, column 24\n    1 | our p()={my (_:int,x)=(true,2);x}\n      |                        ^^^^\n<probe>:8..33: InconsistentTypes\n'}],
        False,
    ),
    (
        'tuple duplicate binders',
        'our p()={my (x:int,x)=(1,2);x}\nsay 3',
        [{'rc': 1, 'out': '', 'err': '<probe>:19..20: Duplicate("x")\n'}, {'rc': 1, 'out': '', 'err': '<probe>:19..20: Duplicate("x")\n'}],
        False,
    ),
    (
        'list typed front case',
        'our f(n:int)=case [n,2]: [(x:float),.._] -> x, _ -> 0.0\nsay:f 41',
        [{'rc': 1, 'out': '', 'err': '<probe>:28..34: Unsupported(PatternTypeAnnotation)\n    --> line 1, column 29\n    1 | our f(n:int)=case [n,2]: [(x:float),.._] -> x, _ -> 0.0\n      |                             ^^^^^^\nhint: This form is recognized by the parser but cannot be compiled in this context. Isolate the indicated expression to check its types and effects.\n'}, {'rc': 1, 'out': '', 'err': '<probe>:28..34: Unsupported(PatternTypeAnnotation)\n    --> line 1, column 29\n    1 | our f(n:int)=case [n,2]: [(x:float),.._] -> x, _ -> 0.0\n      |                             ^^^^^^\nhint: This form is recognized by the parser but cannot be compiled in this context. Isolate the indicated expression to check its types and effects.\n'}],
        False,
    ),
    (
        'local named tuple formal unknown',
        'our p()={my g((_:missing_type,x))=x;2}\nsay 3',
        None,
        True,
    ),
    (
        'module tuple binding unknown',
        'my (u:missing_type,x)=(1,2)\nsay 3',
        None,
        True,
    ),
    (
        'grouped positional binder unknown',
        'our p()={my ((u:missing_type,x))=(1,2);x}\nsay 3',
        None,
        True,
    ),
    (
        'first source leaf unknown',
        'our p()={my (u:missing_type,x:other_missing)=(1,2);x}\nsay 3',
        None,
        True,
    ),
    (
        'opened constructor sibling unchanged',
        'enum flag=off|on\nuse flag::*\nour p()={my (x:missing_type,off)=(1,flag::off);2}\nsay 3',
        None,
        False,
    ),
    (
        'opened annotated constructor unchanged',
        'enum flag=off|on\nuse flag::*\nour p()={my (off:missing_type,x)=(flag::off,1);2}\nsay 3',
        None,
        False,
    ),
    (
        'prelude constructor sibling unchanged',
        'our p()={my (x:missing_type,nil)=(1,opt::nil);2}\nsay 3',
        None,
        False,
    ),
    (
        'prelude annotated constructor unchanged',
        'our p()={my (nil:missing_type,x)=(opt::nil,1);2}\nsay 3',
        None,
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
    skipped = 0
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
            elif earlier is not None:
                assert current == earlier, (label, current)
            elif not args.before:
                print(label, "SKIP (requires --before)")
                skipped += 1
                continue
            if args.before:
                before = [call(args.before, path, mode) for mode in ("check", "run")]
                if earlier is not None:
                    assert before == earlier, (label, before)
                elif corrected:
                    print(label, "before (no recorded oracle):", before)
                else:
                    assert current == before, (label, before, current)
            print(label, "PASS")
    print(f"{len(CASES) - skipped} cases passed; {skipped} require --before.")


if __name__ == "__main__":
    main()
