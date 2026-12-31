"""Check that written inline type names are resolved before ordinary evaluation."""
import argparse
import subprocess
import json
import os
import re
from pathlib import Path
from tempfile import TemporaryDirectory

BAD = [
    "our p()=(1 as missing_type)\nsay 3",
    "our p()=(1 as missing_type int)\nsay 3",
    "our p()=([] as list (missing_type int))\nsay 3",
    "our p()=(1, 2) as (int, missing_type int)\nsay 3",
    "our f(x:missing_type int)=7\nsay 3",
    "our f(x):missing_type int=x\nsay 3",
    "our f(x:list (missing_type int))=7\nsay 3",
    "our f(x:{a?:int,a:missing_type int})=7\nsay 3",
    "our f(x:{a:int,a:list missing_type})=7\nsay 3",
    "our p()={my unused=(1 as ((missing_type)));2}\nsay 3",
    "our p=\\()->(1 as missing_type)\nsay 3",
    "mod child:\n    our p()=(1 as missing_type)\nsay 3",
    "our p()=([] as list missing_type)\nsay 3",
    "our p()=([] as list (list missing_type))\nsay 3",
    "our p()=([] as array missing_type)\nsay 3",
    "our p()=(1, 2) as (int, missing_type)\nsay 3",
    "our p()=({x:1,y:2,} as {x:int,y:missing_type})\nsay 3",
    "our p()=((1, 2), 3) as ((int, missing_type), int)\nsay 3",
    "our p()=[] as list (int, missing_type)\nsay 3",
    "our p()=({x:1,y:[2],} as {x:int,y:list missing_type})\nsay 3",
    "our p()=({x:1,} as {x?:int,x:missing_type})\nsay 3",
]
ARITY_BAD = [
    ("our p()=(1 as int int)\nsay 3", "int int"),
    ("our p()=([] as list int bool)\nsay 3", "list int bool"),
    ("our p()=([] as list)\nsay 3", "list"),
]
QUALIFIED_BAD = [
    ("our p(x)=x as std::text::regex::captures int\nsay 3", "captures", "::captures"),
    ("our p(x)=x as std::text::regex::absent int\nsay 3", "absent", "::absent"),
    ("our p(x:std::text::regex::captures int)=x\nsay 3", "captures", "::captures"),
    ("our p(x)=x as (int,std::text::regex::captures)\nsay 3", "captures", "::captures"),
    ("our p(x)=x as std::text::path::of_bytes int\nsay 3", "of_bytes", "::of_bytes"),
    ("our p(x)=x as std::text::path::absent int\nsay 3", "absent", "::absent"),
    ("our p()=if true: 1 else: std::text::regex::not_exported()\nsay 3", "not_exported", "::not_exported"),
    ("our p()=std::text::path::not_exported()\nsay 3", "not_exported", "::not_exported"),
    ("our p(x)=x as (int,absent::item)\nsay 3", "absent", "absent::item"),
    ("our p(x)=x as {a:absent::item}\nsay 3", "absent", "absent::item"),
    ("our p(x)=x as {a?:int,a:absent::item}\nsay 3", "absent", "absent::item"),
    ("our p(x)=x as list (int,absent::item)\nsay 3", "absent", "absent::item"),
    ("our p(x)=x as (int,std::control::var::absent)\nsay 3", "absent", "::absent"),
    ("our p(x)=x as (int,std::data::list::absent)\nsay 3", "absent", "::absent"),
    ("our p()=(1 as absent::item int)\nsay 3", "absent", "absent::item int"),
    ("our p(x)=x as absent::ref _ int\nsay 3", "absent", "absent::ref _ int"),
    ("our p()=([] as list (absent::item int))\nsay 3", "absent", "absent::item int"),
    ("our p()=(1,2) as (int,absent::item int)\nsay 3", "absent", "absent::item int"),
    ("our p()=({x:1,} as {x:absent::item int})\nsay 3", "absent", "absent::item int"),
    ("our p()=({x:1,} as {x?:int,x:absent::item int})\nsay 3", "absent", "absent::item int"),
    ("our p()=({x:1,} as {x:int,x:absent::item})\nsay 3", "absent", "absent::item"),
    ("our p()=({x:1,} as {x:int,x:absent::item int})\nsay 3", "absent", "absent::item int"),
    ("our p(x)=x as std::control::var::absent int\nsay 3", "absent", "::absent"),
    ("our p(x)=x as std::data::list::absent int\nsay 3", "absent", "::absent"),
    ("mod owner:\n    my struct box 'a {v:'a}\nour p(x)=x as owner::box int\nsay 3", "box", "::box"),
    ("mod owner:\n    pub struct box 'a {v:'a}\nour p(x)=x as owner::missing int\nsay 3", "missing", "::missing"),
    ("mod owner:\n    pub my box=3\nour p(x)=x as owner::box int\nsay 3", "box", "::box"),
]
GOOD = [
    ("our p(p:std::text::path::path)=p.show\nmy q=std::text::path::of_bytes (std::text::str::to_bytes \"abc\")\nsay: p(q)", "abc\n"),
    ("say: std::text::regex::is_match \"a\" \"abc\"", "ok true\n"),
    ("mod std:\n    pub mod text:\n        pub mod regex:\n            pub struct captures 'a {v:'a}\nour p(x)=x as std::text::regex::captures int\nsay 3", "3\n"),
    ("mod std:\n    pub mod text:\n        pub mod path:\n            pub struct of_bytes 'a {v:'a}\nour p(x)=x as std::text::path::of_bytes int\nsay 3", "3\n"),
    ("mod std:\n    pub mod text:\n        pub mod regex:\n            pub not_exported()=7\nsay: std::text::regex::not_exported()", "7\n"),
    ("mod owner:\n    pub type scalar=int\nour p()=(1,2) as (int,owner::scalar)\nsay 3", "3\n"),
    ("mod std:\n    pub mod control:\n        pub mod var:\n            pub type scalar=int\nour p(x)=x as (int,std::control::var::scalar)\nsay 3", "3\n"),
    ("our p()=[] as std::data::list::list int\nsay: p()", "[]\n"),
    ("our p(x)=x as std::control::var::ref _ int\nsay 3", "3\n"),
    ("our p(x)=x as std::prelude::ref _ int\nsay 3", "3\n"),
    ("mod std:\n    pub mod prelude:\n        pub struct ref 'a 'b {value:'b}\nour p(x)=x as std::prelude::ref int str\nsay 3", "3\n"),
    ("mod owner:\n    pub type seq 'a=list 'a\nour p()=[] as owner::seq int\nsay: p()", "[]\n"),
    ("mod owner:\n    pub struct box 'a {v:'a}\nour p(x)=x as owner::box int\nsay 3", "3\n"),
    ("mod owner:\n    struct box 'a {v:'a}\nour p(x)=x as owner::box int\nsay 3", "3\n"),
    ("our f(x:vec float)=x\nsay 3", "3\n"),
    ("our f(x:mat float)=x\nsay 3", "3\n"),
    ("our p(x)=x as vec float\nsay 3", "3\n"),
    ("our p(x)=x as mat float\nsay 3", "3\n"),
    ("our f(x:(vec float) -> (mat float))=7\nsay 3", "3\n"),
    ("our p()=(41 as int)+1\nsay: p()", "42\n"),
    ("type scalar=int\nour p()=(41 as scalar)+1\nsay: p()", "42\n"),
    ("our p()=(1 as ((int)))\nsay 3", "3\n"),
    ("mod child:\n    pub type scalar=int\nour p()=(1 as child::scalar)\nsay 3", "3\n"),
    ("our p()=([] as list (list int))\nsay 3", "3\n"),
    ("our p()=(1, 2) as (int, int)\nsay 3", "3\n"),
    ("our p()=({x:1,y:2,} as {x:int,y:int})\nsay 3", "3\n"),
    ("our p()=({missing_type:1,} as {missing_type:int})\nsay 3", "3\n"),
    ("our p()=({x:1,} as {x:int,x:missing_type})\nsay 3", "3\n"),
    ("our p()=({x:1,} as {x:int,x?:missing_type})\nsay 3", "3\n"),
    ("our p()=(1,) as (int,)\nsay 3", "3\n"),
    ("type elem=list int\nour p()=([] as list elem)\nsay 3", "3\n"),
    ("type seq 'a=list 'a\nour p()=([] as seq int)\nsay 3", "3\n"),
    ("our p()=([] as list int)\nsay: p()", "[]\n"),
    ("our p()=([] as list (list int))\nsay: p()", "[]\n"),
    ("our p()=([] as std::data::list::list (list int))\nsay 3", "3\n"),
    ("our p()=([] as std::prelude::list int)\nsay 3", "3\n"),
    ("struct list 'e {f:()->['e] int}\nour p(x)=x as list 'e\nsay 3", "3\n"),
    ("struct int 'a {v:'a}\nour p(x)=x as int str\nsay 3", "3\n"),
    ("struct wrap 'f 'a {v:'f 'a}\nour f(x:wrap list int)=7\nsay 3", "3\n"),
    ("struct wrap 'f 'a {v:'f 'a}\nour p(x)=x as wrap list int\nsay 3", "3\n"),
    ("our f(x:'f 'a)=7\nsay 3", "3\n"),
    ("type seq 'a=list 'a\nour f(x:seq int)=7\nsay 3", "3\n"),
    ("our p()=({x:1,} as {x:int,x:missing_type int})\nsay 3", "3\n"),
    ("our f(x:{a:int,a:missing_type int})=7\nsay 3", "3\n"),
    ("our f(x:{a:int,a:list (missing_type int)})=7\nsay 3", "3\n"),
    ("our f(x:{a:int,a:(int,missing_type int)})=7\nsay 3", "3\n"),
]

ROLE_GOOD = ("role Container 'a:\n    type item\n    our a.get: item\nstruct box 'a {value:'a}\nimpl Container (box 'x):\n    type item='x\n    our b.get=b.value\nour read b = b.get\nsay: read (box {value:42})", "42\n")

def observe(exe, source, linked, flags):
    with TemporaryDirectory() as td:
        root = Path(td)
        (root / ("model.yu" if linked else "main.yu")).write_text(source + "\n")
        if linked:
            (root / "main.yu").write_text("mod model;\nsay 3\n")
        p = subprocess.run([exe, *flags, "main.yu"], cwd=root, capture_output=True,
                           text=True, timeout=20,
                           env={**os.environ, "YULANG_CACHE": "off", "YULANG_OFFLINE": "1"})
        return dict(rc=p.returncode, out=p.stdout, err=p.stderr.replace(td + os.sep, ""))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=lambda p: str(Path(p).resolve()))
    parser.add_argument("--before", type=lambda p: str(Path(p).resolve()))
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    records = []
    controls = GOOD + [("our p()=([] as list int)\nsay 3", "3\n")]
    for bad, cases in [(True, [(s, "missing_type") for s in BAD] +
                              [("our p()=(1 as missing_ns::item)\nsay 3", "missing_ns")]),
                       (False, controls)]:
        for source, expected in cases:
            for linked in (False, True):
                for flags in (["check", "--types-full"], ["run"]):
                    a = observe(args.cli, source, linked, flags)
                    b = observe(args.before, source, linked, flags) if args.before else None
                    if bad:
                        ok = a["rc"] == 1 and not a["out"] and f'Unknown("{expected}")' in a["err"]
                        if expected == "missing_type":
                            start = source.rfind(expected)
                            ok &= f":{start}..{start+len(expected)}:" in a["err"]
                    else:
                        ok = a["rc"] == 0 and (b == a if b else True)
                        if linked and flags[0] == "check":
                            # Compare with the entry declaration's exact type,
                            # qualifying the resolved owner, not with ellipsis.
                            restored = {
                                "struct wrap 'f 'a {v:'f 'a}\nour f(x:wrap list int)=7\nsay 3": ("f", "model::wrap list int -> int"),
                                "struct wrap 'f 'a {v:'f 'a}\nour p(x)=x as wrap list int\nsay 3": ("p", "model::wrap('a, ('b & int), list 'c) -> model::wrap('a, 'b, list 'c)"),
                            }.get(source)
                            if restored:
                                name, ty = restored
                                ok = (a == {"rc": 0, "out": f"model::{name}: {ty}\n", "err": ""}
                                      and (b is None or b == a or b == {"rc": 0, "out": f"model::{name}: …\n", "err": ""}))
                        if not linked and flags == ["run"]:
                            ok &= a["out"] == expected
                    records.append(dict(source=source, linked=linked, flags=flags, expected=expected,
                                        before=b, after=a, passed=ok))
    for source, spelling in ARITY_BAD:
        for linked in (False, True):
            for flags in (["check", "--types-full"], ["run"]):
                after = observe(args.cli, source, linked, flags)
                before = observe(args.before, source, linked, flags) if args.before else None
                # Check the full written type, ignoring only leading/trailing trivia.
                owner = "model.yu" if linked else "main.yu"
                first = after["err"].splitlines()[:1]
                span = re.fullmatch(rf"{owner}:(\d+)\.\.(\d+): Arity", first[0]) if first else None
                passed = (after["rc"] == 1 and not after["out"] and span is not None
                          and source[int(span[1]):int(span[2])].strip() == spelling)
                records.append(dict(source=source, linked=linked, flags=flags,
                                    expected="Arity", before=before, after=after, passed=passed))
    for source, name, spelling in QUALIFIED_BAD:
        for linked in (False, True):
            for flags in (["check", "--types-full"], ["run"]):
                after = observe(args.cli, source, linked, flags)
                before = observe(args.before, source, linked, flags) if args.before else None
                owner = "model.yu" if linked else "main.yu"
                first = after["err"].splitlines()[:1]
                span = re.fullmatch(rf'{owner}:(\d+)\.\.(\d+): Unknown\("{name}"\)', first[0]) if first else None
                passed = (after["rc"] == 1 and not after["out"] and span is not None
                          and source[int(span[1]):int(span[2])].strip() == spelling)
                records.append(dict(source=source, linked=linked, flags=flags,
                                    expected=f"Unknown({name})", before=before, after=after, passed=passed))
    # Associated-output declarations are checked in the ordinary entry;
    # do not introduce a new requirement on nested-module role support.
    source, expected = ROLE_GOOD
    for flags in (["check", "--types-full"], ["run"]):
        after = observe(args.cli, source, False, flags)
        before = observe(args.before, source, False, flags) if args.before else None
        passed = after["rc"] == 0 and (before == after if before else True)
        if flags == ["run"]:
            passed &= after["out"] == expected
        records.append(dict(source=source, linked=False, flags=flags,
                            expected=expected, before=before, after=after, passed=passed))
    if args.json:
        args.json.write_text(json.dumps(records, indent=2, ensure_ascii=False) + "\n")
    failures = [r for r in records if not r["passed"]]
    print(f"PASS {len(records)-len(failures)}/{len(records)} ordinary written inline names")
    if failures:
        raise SystemExit(json.dumps(failures, indent=2, ensure_ascii=False))
