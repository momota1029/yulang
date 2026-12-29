#!/usr/bin/env python3
"""Check transparent grouping in ordinary scalar and nominal case patterns.

Run from the repository root:
    python3 notes/verification/grouped-case-patterns/check.py /path/to/yulang
Optionally pass --before /path/to/yulang to compare the uncorrected release.
The CLI and real-Wasm regression suites remain separate checks.
"""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
FIXTURES = ROOT / "crates/yu-core/tests/fixtures"


def fixture(name):
    return (FIXTURES / name).read_text(encoding="utf-8")


# Label, source, expected exit, output or diagnostic, earlier behavior.
CASES = [
    (
        'grouped scalar case fixture',
        fixture("grouped-scalar-case-annotation.yu"),
        0, '41.0\n1\n41.0\n42\n(41.0, (41, true))\n(41.0, 41, true)\n41.0\n(41.0, true, 2)\n(41.0, true)\n', 'Unsupported(TypeExpression)',
    ),
    (
        'grouped ordinary scalar int',
        'say: case 41: x:((int))->x+1',
        0, '42\n', 'Unsupported(TypeExpression)',
    ),
    (
        'plain ordinary scalar view',
        'say: case 41: x:float->x',
        0, '41.0\n', 'same',
    ),
    (
        'grouped ordinary scalar widening',
        'say: case 41: x:((float))->x',
        0, '41.0\n', 'Unsupported(TypeExpression)',
    ),
    (
        'grouped ordinary tuple scalar',
        'say: case (41,true): ((x:((float))),b)->(x,b)',
        0, '(41.0, true)\n', 'Unsupported(TypeExpression)',
    ),
    (
        'grouped ordinary record scalar',
        'say: case {x:41,y:true}: {x:(a:((float)))} as whole -> (a,whole.x,whole.y)',
        0, '(41.0, 41, true)\n', 'Unsupported(TypeExpression)',
    ),
    (
        'grouped directly tagged scalar',
        'say: case (:pt 41): :pt (x:((float)))->x',
        0, '41.0\n', 'same',
    ),
    (
        'grouped directly tagged nested tuple',
        'say: case (:pt ((41,true),2)): :pt (((x:((float))),y),z)->(x,y,z)',
        0, '(41.0, true, 2)\n', 'same',
    ),
    (
        'grouped directly tagged record',
        'say: case (:pt {a:41,b:true}): :pt {a:(x:((float))),b:y}->(x,y)',
        0, '(41.0, true)\n', 'same',
    ),
    (
        'grouped scoped scalar alias',
        'type scalar=int\nmod m:\n    type scalar=float\n    pub pick(n:int)=case n: x:((scalar))->x\nsay: m::pick 41',
        0, '41.0\n', 'Unsupported(TypeExpression)',
    ),
    (
        'grouped nominal unary payload',
        'our f () = case opt::just 41:\n    opt::just (n: ((float))) -> n / 2.0\n    _ -> 0.0\nsay: f()',
        0, '20.5\n', 'nominal-refined',
    ),
    (
        'grouped ordinary dormant mismatch',
        'our f(n:int)=case n: _->1, x:((bool))->0\nsay 3',
        1, 'InconsistentTypes', 'Unsupported(TypeExpression)',
    ),
    (
        'grouped tagged dormant mismatch',
        'our f(n:int)=case (:pt n): :pt raw->raw, :pt (x:((bool)))->0\nsay 3',
        1, 'InconsistentTypes', 'false-accept',
    ),
    (
        'grouped tagged nested dormant mismatch',
        'our f(n:int)=case (:pt ((n,true),2)): :pt raw->1, :pt (((x:((bool))),y),z)->0\nsay 3',
        1, 'InconsistentTypes', 'false-accept',
    ),
    (
        'grouped tagged record dormant mismatch',
        'our f(n:int)=case (:pt {a:n,b:true}): :pt raw->1, :pt {a:(x:((bool))),b:y}->0\nsay 3',
        1, 'InconsistentTypes', 'false-accept',
    ),
    (
        'plain tagged nested dormant mismatch',
        'our f(n:int)=case (:pt ((n,true),2)): :pt raw->1, :pt (((x:bool),y),z)->0\nsay 3',
        1, 'InconsistentTypes', 'same',
    ),
    (
        'plain tagged record dormant mismatch',
        'our f(n:int)=case (:pt {a:n,b:true}): :pt raw->1, :pt {a:(x:bool),b:y}->0\nsay 3',
        1, 'InconsistentTypes', 'same',
    ),
    (
        'grouped sole guard not coverage',
        'our f(n:int)=case n: x:((int)) if true->x\nsay: f 41',
        1, 'NonExhaustiveCase', 'Unsupported(TypeExpression)',
    ),
    (
        'grouped singleton product rejected',
        'case 41: x:((int,))->x',
        1, 'Unsupported(TypeExpression)', 'same',
    ),
    (
        'grouped arrow rejected',
        'case 41: x:((int->int))->x',
        1, 'Syntax', 'same',
    ),
    (
        'grouped applied list rejected',
        'case 41: x:((list int))->x',
        1, 'Unsupported(TypeExpression)', 'same',
    ),
    (
        'grouped row prefix rejected',
        'case 41: x:(([out] int))->x',
        1, 'Unsupported(TypeExpression)', 'same',
    ),
    (
        'ungrouped row prefix rejected',
        'case 41: x:[out] (int)->x',
        1, 'Unsupported(TypeExpression)', 'same',
    ),
    (
        'whole nominal groups fixture',
        fixture("grouped-nominal-case.yu"),
        0, '20.5\n20.5\n20.5\n9\n(0.0, 20.5, 0.0)\n0\n', 'Unsupported(Pattern)',
    ),
    (
        'plain nominal untyped control',
        'our f()=case opt::just 41:\n    opt::just n -> n/2.0\n    _ -> 0.0\nsay: f()',
        0, '20.5\n', 'same',
    ),
    (
        'grouped nominal untyped',
        'our f()=case opt::just 41:\n    ((opt::just n)) -> n/2.0\n    _ -> 0.0\nsay: f()',
        0, '20.5\n', 'Unsupported(Pattern)',
    ),
    (
        'plain nominal typed control',
        'our f()=case opt::just 41:\n    opt::just (n:float) -> n/2.0\n    _ -> 0.0\nsay: f()',
        0, '20.5\n', 'same',
    ),
    (
        'grouped nominal typed',
        'our f()=case opt::just 41:\n    ((opt::just (n:float))) -> n/2.0\n    _ -> 0.0\nsay: f()',
        0, '20.5\n', 'Unsupported(Pattern)',
    ),
    (
        'plain nested refutable failure',
        'say: case opt::just (opt::nil): opt::just (opt::just n) -> 99, _ -> 7',
        0, '7\n', 'same',
    ),
    (
        'grouped nested refutable failure',
        'say: case opt::just (opt::nil): ((opt::just (opt::just n))) -> 99, _ -> 7',
        0, '7\n', 'Unsupported(Pattern)',
    ),
    (
        'plain nested refutable match',
        'say: case opt::just (opt::just 41): opt::just (opt::just n) -> n+1, _ -> 7',
        0, '42\n', 'same',
    ),
    (
        'grouped nested refutable match',
        'say: case opt::just (opt::just 41): ((opt::just (opt::just n))) -> n+1, _ -> 7',
        0, '42\n', 'Unsupported(Pattern)',
    ),
    (
        'plain nominal invalid nil arity',
        'say: case opt::just 41: opt::nil n -> 0, _ -> 7',
        1, 'Arity', 'same',
    ),
    (
        'grouped nominal invalid nil arity',
        'say: case opt::just 41: ((opt::nil n)) -> 0, _ -> 7',
        1, 'Arity', 'Unsupported(Pattern)',
    ),
    (
        'plain nominal missing payload',
        'say: case opt::just 41: opt::just -> 0, _ -> 7',
        1, 'Arity', 'same',
    ),
    (
        'grouped nominal missing payload',
        'say: case opt::just 41: ((opt::just)) -> 0, _ -> 7',
        1, 'Arity', 'Unsupported(Pattern)',
    ),
    (
        'nominal grouped dormant payload mismatch',
        'pub f()=case opt::just 41: ((opt::just n))->0, ((opt::just (n:bool)))->1, _->2\nsay 3',
        1, 'InconsistentTypes', 'false-accept',
    ),
    (
        'nominal grouped dormant body mismatch',
        'pub f()=case opt::nil: ((opt::nil))->0, ((opt::just (n:int)))->{my wrong:int=true;n}\nsay 3',
        1, 'InconsistentTypes', 'false-accept',
    ),
    (
        'nominal plain dormant body mismatch',
        'pub f()=case opt::nil: opt::nil->0, opt::just (n:int)->{my wrong:int=true;n}\nsay 3',
        1, 'InconsistentTypes', 'same',
    ),
    (
        'nominal plain dormant payload mismatch',
        'pub f()=case opt::just 41: opt::just n->0, opt::just (n:bool)->1, _->2\nsay 3',
        1, 'InconsistentTypes', 'same',
    ),
    (
        'nominal grouped unused Add constraint',
        'pub f()=case opt::nil: ((opt::nil))->0, ((opt::just (n:int)))->true+1\nsay 3',
        0, '3\n', 'nominal-add-refined',
    ),
    (
        'nominal plain unused Add constraint',
        'pub f()=case opt::nil: opt::nil->0, opt::just (n:int)->true+1\nsay 3',
        0, '3\n', 'same',
    ),
    (
        'nominal grouped invoked Add constraint',
        'pub f()=case opt::nil: ((opt::nil))->0, ((opt::just (n:int)))->true+1\nsay: f()',
        1, 'InconsistentTypes', 'Unsupported(Pattern)',
    ),
    (
        'nominal plain invoked Add constraint',
        'pub f()=case opt::nil: opt::nil->0, opt::just (n:int)->true+1\nsay: f()',
        1, 'InconsistentTypes', 'same',
    ),
    (
        'nominal grouped guard not coverage',
        'pub f()=case opt::nil: ((opt::nil))->0, ((opt::just (n:int))) if n>0->n\nf()',
        1, 'NonExhaustiveCase', 'Unsupported(Pattern)',
    ),
    (
        'plain nominal alias rejected',
        'say: case opt::just 41: opt::just n as whole -> n, _ -> 7',
        1, 'Arity', 'same',
    ),
    (
        'grouped nominal alias rejected',
        'say: case opt::just 41: (opt::just n as whole) -> n, _ -> 7',
        1, 'Arity', 'Unsupported(Pattern)',
    ),
    (
        'plain nominal alternation rejected',
        'say: case opt::just 41: opt::just n | opt::just n -> n, _ -> 7',
        1, 'Arity', 'same',
    ),
    (
        'grouped nominal alternation rejected',
        'say: case opt::just 41: (opt::just n | opt::just n) -> n, _ -> 7',
        1, 'Arity', 'Unsupported(Pattern)',
    ),
 ]


def call(binary, path, mode):
    args = [str(binary), "check", "--types-full", str(path)] if mode == "check" else [str(binary), str(path)]
    result = subprocess.run(args, cwd=ROOT, capture_output=True, text=True, timeout=30)
    return result.returncode, result.stdout, result.stderr.replace(str(path), "<source>")


def check_result(result, rc, expected):
    check, run = result
    if rc == 0:
        assert check[0] == run[0] == 0 and check[2] == run[2] == "", result
        assert run[1] == expected, result
    else:
        for code, stdout, stderr in result:
            assert code == 1 and stdout == "", result
            assert re.search(r":\d+\.\.\d+: " + re.escape(expected) + r"(?:\n|$)", stderr), result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda s: Path(s).resolve())
    parser.add_argument("--before", type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "case.yu"
        for label, source, rc, expected, earlier in CASES:
            path.write_text(source, encoding="utf-8")
            current = tuple(call(args.candidate, path, mode) for mode in ("check", "run"))
            try:
                check_result(current, rc, expected)
                if earlier == "nominal-refined":
                    assert current[0] == (0, "f: () -> float\n", ""), current
                if earlier == "nominal-add-refined":
                    assert current[0] == (0, "f: () -> ('a | int | bool) where ('a | int | bool): Add\n", ""), current
                if args.before:
                    before = tuple(call(args.before, path, mode) for mode in ("check", "run"))
                    if earlier == "same":
                        assert before == current, (before, current)
                    elif earlier in ("nominal-refined", "nominal-add-refined"):
                        assert before[0] == (0, "f: …\n", "") and before[1] == current[1], before
                    elif earlier == "false-accept":
                        assert all(code == 0 and stderr == "" for code, _, stderr in before) and before[1][1] == "3\n", before
                    else:
                        assert all(code == 1 and stdout == "" and earlier in stderr for code, stdout, stderr in before), before
            except AssertionError as error:
                raise AssertionError(label) from error
            print(label, "PASS")
    print(f"{len(CASES)} cases passed.")


if __name__ == "__main__":
    main()
