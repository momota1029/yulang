#!/usr/bin/env python3
"""Compare fixed product branch joins before and after the source repair.

Baseline was measured on release afe5a14072a1cd7bb55985875044fb48a81f2e0c.
The preceding closure-list change does not alter these expected results.
No frozen corpus expectation is changed. With --before, each recorded earlier
outcome is independently replayed. The rejected category includes known
earlier false acceptances as well as the earlier invoked failure: both must
be caught before execution with an arity or type diagnostic.
"""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
CASES = [('plain tuple width',
  'solved',
  'our f b = if b: (1,) else: (1,2)\n(f true,f false)',
  [{'rc': 0, 'out': 'f: …\n', 'err': ''}, {'rc': 0, 'out': 'run roots [((1,), (1, 2))]\n', 'err': ''}],
  'f: bool -> ((int,) | (int, int))\n'),
 ('reverse tuple width',
  'solved',
  'our f b = if b: (1,2) else: (1,)\n(f true,f false)',
  [{'rc': 0, 'out': 'f: …\n', 'err': ''}, {'rc': 0, 'out': 'run roots [((1, 2), (1,))]\n', 'err': ''}],
  'f: bool -> ((int, int) | (int,))\n'),
 ('tuple width unused',
  'solved',
  'our f b = if b: (1,) else: (1,2)\nsay 3',
  [{'rc': 0, 'out': 'f: …\n', 'err': ''}, {'rc': 0, 'out': '3\nrun roots [()]\n', 'err': ''}],
  'f: bool -> ((int,) | (int, int))\n'),
 ('tuple nested width',
  'solved',
  'our f b=if b: ((1,),7) else:((1,2),8)\n(f true,f false)',
  [{'rc': 0, 'out': 'f: …\n', 'err': ''},
   {'rc': 0, 'out': 'run roots [(((1,), 7), ((1, 2), 8))]\n', 'err': ''}],
  'f: bool -> (((int,) | (int, int)), int)\n'),
 ('tuple width with id',
  'solved',
  'my identity x=x\nour f b=if b: identity (1,) else: identity (1,2)\n(f true,f false)',
  [{'rc': 0, 'out': 'f: …\n', 'err': ''}, {'rc': 0, 'out': 'run roots [((1,), (1, 2))]\n', 'err': ''}],
  'f: bool -> ((int,) | (int, int))\n'),
 ('union through alias',
  'solved',
  'our f b = if b: (1,) else: (1,2)\nour g b = f b\n(g true,g false)',
  [{'rc': 0, 'out': 'f: …\ng: …\n', 'err': ''},
   {'rc': 0, 'out': 'run roots [((1,), (1, 2))]\n', 'err': ''}],
  'f: bool -> ((int,) | (int, int))\ng: bool -> ((int,) | (int, int))\n'),
 ('union through identity',
  'solved',
  'our f b = if b: (1,) else: (1,2)\nmy identity x = x\nour g b = identity (f b)\n(g true,g false)',
  [{'rc': 0, 'out': 'f: …\ng: …\n', 'err': ''},
   {'rc': 0, 'out': 'run roots [((1,), (1, 2))]\n', 'err': ''}],
  'f: bool -> ((int,) | (int, int))\ng: bool -> ((int,) | (int, int))\n'),
 ('tuple width chain',
  'solved',
  'our f(n:int)=if n==0: (1,) elsif n==1: (1,2) else: (1,2,3)\n(f 0,f 1,f 2)',
  [{'rc': 0, 'out': 'f: …\n', 'err': ''},
   {'rc': 0, 'out': 'run roots [((1,), (1, 2), (1, 2, 3))]\n', 'err': ''}],
  'f: int -> ((int,) | (int, int) | (int, int, int))\n'),
 ('bool case width',
  'solved',
  'our f(b:bool)=case b: true -> (1,), false -> (1,2)\n(f true,f false)',
  [{'rc': 0, 'out': 'f: …\n', 'err': ''}, {'rc': 0, 'out': 'run roots [((1,), (1, 2))]\n', 'err': ''}],
  'f: bool -> ((int,) | (int, int))\n'),
 ('tuple width case',
  'solved',
  'our f(n:int)=case n: 0 -> (1,), _ -> (1,2)\n(f 0,f 1)',
  [{'rc': 0, 'out': 'f: …\n', 'err': ''}, {'rc': 0, 'out': 'run roots [((1,), (1, 2))]\n', 'err': ''}],
  'f: int -> ((int,) | (int, int))\n'),
 ('list case width',
  'solved',
  'our f(xs:array int)=case xs: [] -> (1,), _ -> (1,2)\n(f [],f [1])',
  [{'rc': 0, 'out': 'f: …\n', 'err': ''}, {'rc': 0, 'out': 'run roots [((1,), (1, 2))]\n', 'err': ''}],
  'f: array int -> ((int,) | (int, int))\n'),
 ('tuple vs record parenthesized',
  'solved',
  'our f b = if b: (1,) else: ({x:2,})\n(f true,f false)',
  [{'rc': 0, 'out': 'f: …\n', 'err': ''}, {'rc': 0, 'out': 'run roots [((1,), {x: 2})]\n', 'err': ''}],
  'f: bool -> ((int,) | {x: int})\n'),
 ('nested record parenthesized',
  'solved',
  'our f b = if b: ({x:(1,),}) else: ({x:(1,2),})\n(f true,f false)',
  [{'rc': 0, 'out': 'f: …\n', 'err': ''},
   {'rc': 0, 'out': 'run roots [({x: (1,)}, {x: (1, 2)})]\n', 'err': ''}],
  'f: bool -> {x: ((int,) | (int, int))}\n'),
 ('combined fixture',
  'solved',
  'our forward(b:bool) = if b: (1,) else: (1,2)\n'
  'our reverse(b:bool) = if b: (1,2) else: (1,)\n'
  'our by_case(n:int) = case n: 0 -> (1,), _ -> (1,2)\n'
  'our dynamic(n:int) = if n>0: ({say n;(n,)}) else: ({say 0;(n,n+1)})\n'
  'our recursive(n:int) = if n==0: (1,) elsif n==1: (1,2) else: recursive(n-2)\n'
  '(forward true, forward false, reverse true, reverse false, by_case 0, by_case 1, dynamic 3, dynamic 0, '
  'dynamic 4, dynamic (-1), recursive 2, recursive 3)\n',
  [{'rc': 0, 'out': 'forward: …\nreverse: …\nby_case: …\ndynamic: …\nrecursive: …\n', 'err': ''},
   {'rc': 0,
    'out': '3\n'
           '0\n'
           '4\n'
           '0\n'
           'run roots [((1,), (1, 2), (1, 2), (1,), (1,), (1, 2), (3,), (0, 1), (4,), (-1, 0), (1,), (1, '
           '2))]\n',
    'err': ''}],
  'forward: bool -> ((int,) | (int, int))\n'
  'reverse: bool -> ((int, int) | (int,))\n'
  'by_case: int -> ((int,) | (int, int))\n'
  'dynamic: int -> [out] ((int,) | (int, int))\n'
  'recursive: int -> ((int,) | (int, int))\n'),
 ('bad consumer local unused',
  'rejected',
  'our f b = if b: (1,) else: (1,2)\nour g b={my x:(int,int)=f b;2}\nsay 3',
  [{'rc': 0, 'out': 'f: …\ng: …\n', 'err': ''}, {'rc': 0, 'out': '3\nrun roots [()]\n', 'err': ''}],
  None),
 ('bad return unused',
  'rejected',
  'our f b = if b: (1,) else: (1,2)\nour g(b:bool):(int,int)=f b\nsay 3',
  [{'rc': 0, 'out': 'f: …\ng: …\n', 'err': ''}, {'rc': 0, 'out': '3\nrun roots [()]\n', 'err': ''}],
  None),
 ('bad parameter unused',
  'rejected',
  'our f b = if b: (1,) else: (1,2)\nmy take(x:(int,int))=x\nour g b=take (f b)\nsay 3',
  [{'rc': 0, 'out': 'f: …\ng: …\n', 'err': ''}, {'rc': 0, 'out': '3\nrun roots [()]\n', 'err': ''}],
  None),
 ('bad local function annotation',
  'rejected',
  'our f b = if b: (1,) else: (1,2)\nour g b={my h():(int,int)=f b;2}\nsay 3',
  [{'rc': 0, 'out': 'f: …\ng: …\n', 'err': ''}, {'rc': 0, 'out': '3\nrun roots [()]\n', 'err': ''}],
  None),
 ('bad consumer invoked',
  'rejected',
  'our f b = if b: (1,) else: (1,2)\nour g b={my x:(int,int)=f b;2}\ng false',
  [{'rc': 1, 'out': '', 'err': '<stdin>.yu:57..60: Arity\n'},
   {'rc': 1, 'out': '', 'err': '<stdin>.yu:57..60: Arity\n'}],
  None),
 ('known width false selected',
  'rejected',
  'our f b=if b: (1,) else: (1,2)\nmy x:(int,int)=f false\nx',
  [{'rc': 1, 'out': '', 'err': '<stdin>.yu:46..53: Arity\n'},
   {'rc': 1, 'out': '', 'err': '<stdin>.yu:46..53: Arity\n'}],
  None),
 ('tuple nested width bad',
  'rejected',
  'our f b=if b: ((1,),7) else:((1,2),8)\nour g b={my x:((int,int),int)=f b;2}\nsay 3',
  [{'rc': 0, 'out': 'f: …\ng: …\n', 'err': ''}, {'rc': 0, 'out': '3\nrun roots [()]\n', 'err': ''}],
  None),
 ('tuple vs record wrong parenthesized',
  'rejected',
  'our f b = if b: (1,) else: ({x:2,})\nour g b={my x:(int,)=f b;2}\nsay 3',
  [{'rc': 0, 'out': 'f: …\ng: …\n', 'err': ''}, {'rc': 0, 'out': '3\nrun roots [()]\n', 'err': ''}],
  None),
 ('nested record parenthesized wrong',
  'rejected',
  'our f b = if b: ({x:(1,),}) else: ({x:(1,2),})\nour g b={my x:{x:(int,int)}=f b;2}\nsay 3',
  [{'rc': 0, 'out': 'f: …\ng: …\n', 'err': ''}, {'rc': 0, 'out': '3\nrun roots [()]\n', 'err': ''}],
  None),
 ('bad direct branch unused',
  'same',
  'our g(b:bool)={my x:(int,int)=if b: (1,) else: (1,2);2}\nsay 3',
  [{'rc': 1, 'out': '', 'err': '<stdin>.yu:14..55: InconsistentTypes\n'},
   {'rc': 1, 'out': '', 'err': '<stdin>.yu:14..55: InconsistentTypes\n'}],
  None),
 ('tuple same width',
  'same',
  'our f b=if b: (1,2) else:(3,4)\n(f true,f false)',
  [{'rc': 0, 'out': 'f: bool -> (int, int)\n', 'err': ''},
   {'rc': 0, 'out': 'run roots [((1, 2), (3, 4))]\n', 'err': ''}],
  None),
 ('tuple same width differing leaf',
  'same',
  'our f b=if b: (1,"a") else:(2,3)\n(f true,f false)',
  [{'rc': 0, 'out': 'f: bool -> (int, int | str)\n', 'err': ''},
   {'rc': 0, 'out': 'run roots [((1, "a"), (2, 3))]\n', 'err': ''}],
  None),
 ('tuple same width expected valid',
  'same',
  'our f b=if b: (1,2) else:(3,4)\nour g(b:bool)={my x:(int,int)=f b;x}\n(g true,g false)',
  [{'rc': 0, 'out': 'f: bool -> (int, int)\ng: bool -> (int, int)\n', 'err': ''},
   {'rc': 0, 'out': 'run roots [((1, 2), (3, 4))]\n', 'err': ''}],
  None),
 ('tuple same width wrong leaf',
  'same',
  'our f b=if b: (1,"a") else:(2,3)\nour g b={my x:(int,int)=f b;2}\nsay 3',
  [{'rc': 1, 'out': '', 'err': '<stdin>.yu:41..63: InconsistentTypes\n'},
   {'rc': 1, 'out': '', 'err': '<stdin>.yu:41..63: InconsistentTypes\n'}],
  None),
 ('tuple width list invariant',
  'same',
  'our f(b:bool) = if b: [(1,)] else: [(1,2)]\n(f true,f false)',
  [{'rc': 1, 'out': '', 'err': '<stdin>.yu:16..42: InconsistentTypes\n'},
   {'rc': 1, 'out': '', 'err': '<stdin>.yu:16..42: InconsistentTypes\n'}],
  None),
 ('record width common parenthesized',
  'same',
  'our f b = if b: ({x:1,}) else: ({x:2,y:3})\nour g b=(f b).x\n(g true,g false)',
  [{'rc': 0, 'out': 'f: bool -> {x: int}\ng: bool -> int\n', 'err': ''},
   {'rc': 0, 'out': 'run roots [(1, 2)]\n', 'err': ''}],
  None),
 ('record width wrong field parenthesized',
  'same',
  'our f b = if b: ({x:1,}) else: ({x:2,y:3})\nour g b={my x:{x:int,y:int}=f b;2}\nsay 3',
  [{'rc': 1, 'out': '', 'err': '<stdin>.yu:51..77: InconsistentTypes\n'},
   {'rc': 1, 'out': '', 'err': '<stdin>.yu:51..77: InconsistentTypes\n'}],
  None),
 ('typed tuple opt payload',
  'same',
  'our f b = if b: opt::just (1,) else: opt::just (1,2)\n(f true,f false)',
  [{'rc': 0, 'out': 'f: bool -> opt ((int,) | (int, int))\n', 'err': ''},
   {'rc': 0, 'out': 'run roots [(opt::just (1,), opt::just (1, 2))]\n', 'err': ''}],
  None),
 ('good unit tuple',
  'same',
  'our f b = if b: () else: (1,2)\n(f true,f false)',
  [{'rc': 0, 'out': 'f: bool -> (() | (int, int))\n', 'err': ''},
   {'rc': 0, 'out': 'run roots [((), (1, 2))]\n', 'err': ''}],
  None),
 ('same tuple list control',
  'same',
  'our f b=if b: [(1,2)] else: [(3,4)]\n(f true,f false)',
  [{'rc': 0, 'out': 'f: bool -> array (int, int)\n', 'err': ''},
   {'rc': 0, 'out': 'run roots [([(1, 2)], [(3, 4)])]\n', 'err': ''}],
  None),
 ('upstream width downstream mixed',
  'same',
  'our f(b:bool,c:bool)={my r=if b: ({x:1,}) else: ({x:2,y:3}); if c: r else: (1,)}\nsay 3',
  [{'rc': 0, 'out': 'f: …\n', 'err': ''}, {'rc': 0, 'out': '3\nrun roots [()]\n', 'err': ''}],
  None),
 ('upstream width downstream mixed invoked',
  'same',
  'our f(b:bool,c:bool)={my r=if b: ({x:1,}) else: ({x:2,y:3}); if c: r else: (1,)}\n'
  '(f(true,true),f(false,true),f(false,false))',
  [{'rc': 1,
    'out': '',
    'err': '<stdin>.yu:81..124: Unsupported(OperatorChain)\n'
           '    --> line 2, column 1\n'
           '    2 | (f(true,true),f(false,true),f(false,false))\n'
           '      | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^\n'
           'hint: The compiler cannot combine these calls or operators. Bind the intermediate expressions '
           'to names and check their types separately.\n'},
   {'rc': 1,
    'out': '',
    'err': '<stdin>.yu:81..124: Unsupported(OperatorChain)\n'
           '    --> line 2, column 1\n'
           '    2 | (f(true,true),f(false,true),f(false,false))\n'
           '      | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^\n'
           'hint: The compiler cannot combine these calls or operators. Bind the intermediate expressions '
           'to names and check their types separately.\n'}],
  None),
 ('demand only product source',
  'same',
  'our f(x,b:bool)={my n=x.x; if b: x else: (1,)}\nsay 3',
  [{'rc': 0, 'out': 'f: …\n', 'err': ''}, {'rc': 0, 'out': '3\nrun roots [()]\n', 'err': ''}],
  None),
 ('demand only tuple source',
  'same',
  'our f(x,b:bool)={my n=x.0; if b: x else: (1,)}\nsay 3',
  [{'rc': 0, 'out': "f: ('a,) -> bool -> (('a | int),)\n", 'err': ''},
   {'rc': 0, 'out': '3\nrun roots [()]\n', 'err': ''}],
  None)]


def execute(binary, source):
    result = []
    for args in (["check", "--types-full", "-"], ["--print-roots", "-"]):
        p = subprocess.run([str(binary), *args], cwd=ROOT, input=source,
                           capture_output=True, text=True, timeout=30)
        result.append({"rc": p.returncode, "out": p.stdout, "err": p.stderr})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda s: Path(s).resolve())
    parser.add_argument("--before", type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    failed = []
    for name, category, source, earlier, types in CASES:
        before = execute(args.before, source) if args.before else earlier
        actual = execute(args.candidate, source)
        if category == "solved":
            ok = actual == [
                {"rc": 0, "out": types, "err": ""},
                earlier[1],
            ]
        elif category == "rejected":
            ok = all(x["rc"] != 0 and not x["out"] and
                     ("Arity" in x["err"] or "InconsistentTypes" in x["err"]
                      or "source has lowering errors" in x["err"] and
                      ("not compatible" in x["err"] or "arity" in x["err"]))
                     for x in actual)
        else:
            ok = actual == earlier
        ok = ok and before == earlier
        print(json.dumps({"name": name, "category": category, "source": source,
                          "before": before, "candidate": actual, "ok": ok}), flush=True)
        if not ok:
            failed.append(name)
    print(f"{len(CASES)-len(failed)}/{len(CASES)} cases passed; failures: {failed}")
    raise SystemExit(bool(failed))


if __name__ == "__main__":
    main()
