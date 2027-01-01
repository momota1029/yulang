"""Compare ordinary written Type/Row requirements on entry and linked CLI files."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

SPARE = "struct spare 'h 'b {v:'b}\n"

BAD = [
    (SPARE + "our hold(x:spare 'e int,f:()->['e] int)=7", "Type", "Row"),
    (SPARE + "our hold(f:()->['e] int,x:spare (('e)) int)=7", "Row", "Type"),
    (SPARE + "struct box 'b {v:'b}\nour hold(x:spare (box 'e) int,f:()->['e] int)=7", "Type", "Row"),
    ("our f(x:'e,y:()->['e] int)=7", "Type", "Row"),
    ("our f(y:()->['e] int,x:'e)=7", "Row", "Type"),
    ("our f(x:('e,()->['e] int))=7", "Type", "Row"),
    ("our f((x:'e,y:()->['e] int))=7", "Type", "Row"),
    ("our f(x:{a:'e,b:()->['e] int})=7", "Type", "Row"),
    ("our f(x:['e] 'e)=7", "Row", "Type"),
    ("our f(x:'e):['e] int=7", "Type", "Row"),
    ("our f(x:'e) y: ['e] int=7", "Type", "Row"),
    ("our f(r:ref 'e int,v:'e)=3", "Row", "Type"),
    ("our f(v:'e,r:ref 'e int)=3", "Type", "Row"),
    ("our f(r:ref _ 'e,v:()->['e] int)=3", "Type", "Row"),
    ("our f(r:ref 'e 'e)=3", "Row", "Type"),
    ("our f(r:ref 'e int -> 'e)=3", "Row", "Type"),
    ("our f(r:std::prelude::ref 'e int,v:'e)=3", "Row", "Type"),
    ("use std::prelude::ref as cell\nour f(r:cell 'e int,v:'e)=3", "Row", "Type"),
    ("our f(x:list 'e,y:()->['e] int)=7", "Type", "Row"),
    ("our f(x:array 'e,y:()->['e] int)=7", "Type", "Row"),
    ("our f()={my g(x:'e,y:()->['e] int)=7;2}", "Type", "Row"),
    (r"our f=\(x:'e,y:()->['e] int)->7", "Type", "Row"),
    (r"our f()={my g=\(x:'e,y:()->['e] int)->7;2}", "Type", "Row"),
    (r"our f()={my g:'e -> ['e] int=\x -> 7;2}", "Type", "Row"),
    ("our f(x:'e,y: :{ready,go (()->['e] int)})=7", "Type", "Row"),
    ("act ask:\n    our get: () -> int\nour f(x:'e,y:()->[ask,'e] int)=7", "Type", "Row"),
]

GOOD = [
    SPARE + "our hold(x:spare (list int) int,f:()->['e] int)=7",
    "struct spare 'h 'b {v:'b,f:()->['h] int}\nour hold(x:spare 'e int,f:()->['e] int)=7",
    "our f(x:'a,y:()->['e] int)=7",
    "our f(x:{a:int,a:'e},y:()->['e] int)=7",
    "our f(x:{a:int,a:()->['e] int},y:'e)=7",
    "our f(x:'e,y:'e)=x",
    "our f(x:()->['e] int):['e] int=x()",
    "our f(r:ref _ 'e,v:'e)=3",
    "struct ref 'a 'b {left:'a,right:'b}\nour f(r:ref 'e int,v:'e)=3",
    "mod owner:\n    pub struct ref 'a 'b {first:'a,second:'b}\nuse owner::ref as cell\nour f(r:cell 'e int,v:'e)=3",
    "our f(x:ref 'e int,y:()->['e] int)=7",
    "our f(x:std::prelude::ref 'e int,y:()->['e] int)=7",
    "act ask 'a:\n    our get: () -> 'a\nour f(x:'e,y:()->[ask 'e] int)=7",
    "our f(x:'e)=7\nour g(y:()->['e] int)=7",
    "our f(x:'e)={my g(y:()->['e] int)=7;2}",
    "struct pack {f:'e -> 'e,g:()->['e] int}",
    "struct wrap 'h 'a {v:'h 'a}\nour f(x:wrap list int,y:()->['e] int)=7",
    "type seq 'a=list 'a\nour f(x:seq 'a,y:()->['e] int)=7",
    "our f(x:'a,y: :{ready,go (()->['e] int)})=7",
    r"our f()={my g:'a -> ['e] int=\x -> 7;2}",
    "struct list 'e {f:()->['e] int}\nour f(x:list 'e,y:()->['e] int)=7",
]

# Use a different spelling in each declaration so conflict locations
# always refer to the written actual at the use site, not to a callee.
ROW = "struct rowbox 'r {f:()->['r] int}\n"
PACK = "struct pack 'p {v:list 'p}\n"
BOX = "struct box 'b {v:'b}\n"
ROW_WRAP = "struct outer 'q {v:rowbox 'q}\n"
PACK_WRAP = "struct outer 'q {v:pack 'q}\n"

ACTIVE = "struct outer 'h 'p {v:'h int,r:rowbox 'p}\n"
NOMINAL_BAD = [
    (ROW + "our hold()={my f(x:rowbox 'e,v:'e)=7;2}", "Row", "Type"),
    (ROW + ACTIVE + "struct wrapped 'p {r:outer list 'p}\nour hold(x:wrapped 'e,v:'e)=7", "Row", "Type"),
    (PACK + "our hold(x:pack 'e,f:()->['e] int)=7", "Type", "Row"),
    (BOX + "our hold(x:box (box 'e),f:()->['e] int)=7", "Type", "Row"),
    (ROW + "our hold(x:rowbox 'e,v:'e)=7", "Row", "Type"),
    (ROW + "our hold(v:'e,x:rowbox (('e)))=7", "Type", "Row"),
    (BOX + ROW + "our hold(x:box (rowbox 'e),v:'e)=7", "Row", "Type"),
    *((decl + "our hold(x:outer 'e,v:'e)=7", "Row", "Type") for decl in
      (ROW + ROW_WRAP, ROW_WRAP + ROW)),
    *((decl + "our hold(x:outer 'e,f:()->['e] int)=7", "Type", "Row") for decl in
      (PACK + PACK_WRAP, PACK_WRAP + PACK)),
    (ROW + "struct bad 'e {x:rowbox 'e,v:'e}", "Row", "Type"),
    (PACK + "struct bad 'e {x:pack 'e,f:()->['e] int}", "Type", "Row"),
    ("struct first 'r {a:second 'r,f:()->['r] int}\nstruct second 'r {a:first 'r}\n"
     "our hold(x:second 'e,v:'e)=7", "Row", "Type"),
]
NOMINAL_GOOD = [
    ROW + ACTIVE + "our hold(x:outer list 'e,f:()->['e] int)=7",
    ROW + PACK + "struct separate 'q {r:rowbox 'p,b:pack 'p,v:'q}",
    ROW + ROW_WRAP + "our hold(x:outer 'e,f:()->['e] int)=7",
    ROW + "our hold(x:rowbox 'e,v:'a)=7",
    PACK + "our hold(x:pack 'a,f:()->['e] int)=7",
    ROW + "struct fine 'p {x:rowbox 'r,v:'p}",
    "struct first 'r {a:second 'r}\nstruct second 'r {a:first 'r}\n"
    "our hold(x:first 'e,f:()->['e] int)=7",
    "struct mask 'r {v:{a:int,a:'r}}\nour hold(x:mask 'e,f:()->['e] int)=7",
]

UNSUPPORTED = [
    "our f(x:'e,y:int ['e] -> int)=7",
    "our f(y:int ['e] -> int,x:'e)=7",
    "our f(x:'a,y:int ['e] -> int)=7",
]

UNKNOWN = "our f(x:'e,y:()->['e] int,z:missing)=7"


def observe(cli, cwd, flags):
    p = subprocess.run(
        [str(cli), *flags, "main.yu"], cwd=cwd, capture_output=True, text=True,
        timeout=20, env={**os.environ, "YULANG_CACHE": "off"},
    )
    return dict(rc=p.returncode, out=p.stdout, err=p.stderr.replace(str(cwd) + os.sep, ""))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda x: Path(x).resolve())
    parser.add_argument("--before", type=lambda x: Path(x).resolve())
    parser.add_argument("--json", type=Path)
    parser.add_argument("--nominal", action="store_true", help="only the used nominal parameter cases")
    args = parser.parse_args()
    records, failures = [], []
    for linked in (False, True):
        cases = [(src, (earlier, later)) for src, earlier, later in BAD]
        cases.extend((src, None) for src in GOOD)
        cases.append((UNKNOWN, "Unknown"))
        cases.extend((src, "Unsupported") for src in UNSUPPORTED)
        if args.nominal:
            cases.clear()
        cases.extend((src, (earlier, later)) for src, earlier, later in NOMINAL_BAD)
        cases.extend((src, None) for src in NOMINAL_GOOD)
        for declaration, expected in cases:
            with TemporaryDirectory() as folder:
                root = Path(folder)
                owner = "model.yu" if linked else "main.yu"
                source = declaration + ("\n" if linked else "\nsay 3\n")
                (root / owner).write_text(source)
                if linked:
                    (root / "main.yu").write_text("mod model;\nsay 3\n")
                for flags in (["check", "--types-full"], ["run", "--print-roots"]):
                    before = observe(args.before, root, flags) if args.before else None
                    after = observe(args.candidate, root, flags)
                    record = dict(owner=owner, source=source, flags=flags, before=before, after=after)
                    records.append(record)
                    if isinstance(expected, tuple):
                        earlier, later = expected
                        second = source.rindex("'e")
                        # In a conflicting structure the formal declaration is not itself a use.
                        first = source.rindex("'e", 0, second)
                        diagnostic = (
                            f'{owner}:{second}..{second + 2}: InconsistentKinds '
                            f'{{ expected: "{later}", actual: "{earlier}", first: {first}..{first + 2} }}'
                        )
                        ok = (after["rc"] == 1 and not after["out"]
                              and after["err"].splitlines()[:1] == [diagnostic])
                    elif expected == "Unknown":
                        start = source.index("missing")
                        diagnostic = f'{owner}:{start}..{start + 7}: Unknown("missing")'
                        ok = (after["rc"] == 1 and not after["out"]
                              and after["err"].splitlines()[:1] == [diagnostic]
                              and (before is None or before == after))
                    elif expected == "Unsupported":
                        ok = (after["rc"] == 1 and not after["out"]
                              and "Unsupported(TypeArrowTail)" in after["err"]
                              and (before is None or before == after))
                    else:
                        restored = linked and flags[0] == "check" and declaration == "struct wrap 'h 'a {v:'h 'a}\nour f(x:wrap list int,y:()->['e] int)=7"
                        if restored:
                            ok = (after == {"rc": 0, "out": "model::f: model::wrap list int -> () -> ['e] int -> int\n", "err": ""}
                                  and (before is None or before == after or before == {"rc": 0, "out": "model::f: …\n", "err": ""}))
                        else:
                            ok = (after["rc"] == 0 and not after["err"]
                                  and (flags[0] == "check" or after["out"] == "3\nrun roots [()]\n")
                                  and (before is None or before == after))
                    if not ok:
                        failures.append(record)
    if args.json:
        args.json.write_text(json.dumps(records, indent=2, ensure_ascii=False) + "\n")
    if failures:
        raise SystemExit(json.dumps(failures, indent=2, ensure_ascii=False))
    print(f"PASS {len(records)} entry/linked CLI observations")


if __name__ == "__main__":
    main()
