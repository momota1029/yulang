#!/usr/bin/env python3
"""Verify declared operation resolution without executing dormant bodies."""
from pathlib import Path
import argparse, json, os, subprocess
ROOT = Path(__file__).resolve().parents[3]
CASES = [('dormant',
  'act ask:\n    our get: () -> int\nour f()=ask::missing()\nsay 1',
  [{'rc': 1, 'out': '', 'err': '<stdin>.yu:40..43: Unknown("missing")\n'},
   {'rc': 1, 'out': '', 'err': '<stdin>.yu:40..43: Unknown("missing")\n'}]),
 ('annotated',
  'act ask:\n    our get: () -> int\nour f(): [ask] int=ask::missing()\nsay 1',
  [{'rc': 1, 'out': '', 'err': '<stdin>.yu:51..54: Unknown("missing")\n'},
   {'rc': 1, 'out': '', 'err': '<stdin>.yu:51..54: Unknown("missing")\n'}]),
 ('called',
  'act ask:\n    our get: () -> int\nour f()=ask::missing()\nsay: f()',
  [{'rc': 1, 'out': '', 'err': '<stdin>.yu:40..43: Unknown("missing")\n'},
   {'rc': 1, 'out': '', 'err': '<stdin>.yu:40..43: Unknown("missing")\n'}]),
 ('known',
  'act ask:\n    our get: () -> int\nour f()=ask::get()\nsay 1',
  [{'rc': 0, 'out': 'f: () -> [ask] int\n', 'err': ''},
   {'rc': 0, 'out': '1\nrun roots [()]\n', 'err': ''}]),
 ('wrong arity',
  'act ask:\n    our get: () -> int\nour f()=ask::get 4\nsay 1',
  [{'rc': 1, 'out': '', 'err': '<stdin>.yu:40..50: InconsistentTypes\n'},
   {'rc': 1, 'out': '', 'err': '<stdin>.yu:40..50: InconsistentTypes\n'}]),
 ('ordinary shadow',
  'act ask:\n'
  '    our get: () -> int\n'
  'mod child:\n'
  '    mod ask:\n'
  '        our missing()=7\n'
  '    our f()=ask::missing()\n'
  'say: child::f()',
  [{'rc': 0, 'out': 'child::f: () -> int\n', 'err': ''},
   {'rc': 0, 'out': '7\nrun roots [()]\n', 'err': ''}]),
 ('host control',
  'our f()=out::write "x"\nsay 1',
  [{'rc': 0, 'out': 'f: () -> [out] ()\n', 'err': ''},
   {'rc': 0, 'out': '1\nrun roots [()]\n', 'err': ''}]),
 ('ambiguous unused',
  'mod o:\n'
  '    our act ask:\n'
  '        our get: () -> int\n'
  'mod p:\n'
  '    our act ask:\n'
  '        our get: () -> int\n'
  'use o::*\n'
  'use p::*\n'
  'say 1',
  [{'rc': 0, 'out': '', 'err': ''}, {'rc': 0, 'out': '1\nrun roots [()]\n', 'err': ''}]),
 ('qualified called',
  'mod o:\n    our act ask:\n        our get: () -> int\nour f()=o::ask::nope()\nsay: f()',
  [{'rc': 1, 'out': '', 'err': '<stdin>.yu:59..60: Unknown("nope")\n'},
   {'rc': 1, 'out': '', 'err': '<stdin>.yu:59..60: Unknown("nope")\n'}]),
 ('qualified dormant',
  'mod o:\n    our act ask:\n        our get: () -> int\nour f()=o::ask::nope()\nsay 1',
  [{'rc': 1, 'out': '', 'err': '<stdin>.yu:59..60: Unknown("nope")\n'},
   {'rc': 1, 'out': '', 'err': '<stdin>.yu:59..60: Unknown("nope")\n'}]),
 ('renamed called',
  'mod o:\n'
  '    our act ask:\n'
  '        our get: () -> int\n'
  'use o::ask as q\n'
  'our f()=q::nope()\n'
  'say: f()',
  [{'rc': 1, 'out': '', 'err': '<stdin>.yu:75..76: Unknown("nope")\n'},
   {'rc': 1, 'out': '', 'err': '<stdin>.yu:75..76: Unknown("nope")\n'}]),
 ('renamed dormant',
  'mod o:\n    our act ask:\n        our get: () -> int\nuse o::ask as q\nour f()=q::nope()\nsay 1',
  [{'rc': 1, 'out': '', 'err': '<stdin>.yu:75..76: Unknown("nope")\n'},
   {'rc': 1, 'out': '', 'err': '<stdin>.yu:75..76: Unknown("nope")\n'}]),
 ('ambiguous called',
  'mod o:\n'
  '    our act ask:\n'
  '        our get: () -> int\n'
  'mod p:\n'
  '    our act ask:\n'
  '        our get: () -> int\n'
  'use o::*\n'
  'use p::*\n'
  'our f()=ask::get()\n'
  'say: f()',
  [{'rc': 1, 'out': '', 'err': '<stdin>.yu:128..131: Ambiguous("ask")\n'},
   {'rc': 1, 'out': '', 'err': '<stdin>.yu:128..131: Ambiguous("ask")\n'}]),
 ('ambiguous dormant',
  'mod o:\n'
  '    our act ask:\n'
  '        our get: () -> int\n'
  'mod p:\n'
  '    our act ask:\n'
  '        our get: () -> int\n'
  'use o::*\n'
  'use p::*\n'
  'our f()=ask::get()\n'
  'say 1',
  [{'rc': 1, 'out': '', 'err': '<stdin>.yu:128..131: Ambiguous("ask")\n'},
   {'rc': 1, 'out': '', 'err': '<stdin>.yu:128..131: Ambiguous("ask")\n'}])]
def execute(binary, source):
    rows=[]
    for flags in (["check","--types-full","-"], ["--print-roots","-"]):
        result=subprocess.run([str(binary),*flags],input=source,cwd=ROOT,
                              text=True,capture_output=True,timeout=30,
                              env={**os.environ,"YULANG_CACHE":"off"})
        rows.append({"rc":result.returncode,"out":result.stdout,"err":result.stderr})
    return rows
if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate",type=lambda p:Path(p).resolve())
    parser.add_argument("--before",required=True,type=lambda p:Path(p).resolve())
    args=parser.parse_args()
    failed=[]
    for name,source,expected in CASES:
        before,candidate=execute(args.before,source),execute(args.candidate,source)
        ok=candidate==expected
        print(json.dumps(dict(name=name,source=source,before=before,candidate=candidate,ok=ok),ensure_ascii=False),flush=True)
        if not ok: failed.append(name)
    print(f"{len(CASES)-len(failed)}/{len(CASES)} cases passed: {failed}")
    raise SystemExit(bool(failed))
