"""Check written value-type arity using the ordinary CLI before evaluation."""

import argparse
import json
import os
import re
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

BAD = [
    ("our f(x:int int)=7", "int int"),
    ("our f(x:list)=7", "list"),
    ("our f(x:list int int)=7", "list int int"),
    ("our f=\\(x:int int)->7", "int int"),
    ("our f():int int=7", "int int"),
    ("our f(x:(int int,bool))=7", "int int"),
    ("our f(x:list (int int))=7", "int int"),
    ("our f(x:{v:int int})=7", "int int"),
    ("struct holder {v:int int}", "int int"),
    ("enum choice {tag {v:int int},wait}", "int int"),
    ("struct pair 'a 'b {l:'a,r:'b}\nour f(x:pair int)=7", "pair int"),
]
# Existing missing-name diagnostics must take priority over a new arity
# diagnostic at an earlier value position of the same signature/payload.
UNKNOWN = [
    "enum e:\n    c list missing",
    "our f(x:(list,missing))=7",
    "our f(x:{x:list,y:missing})=7",
    "our f(x:list -> missing)=7",
]
GOOD = [
    "our f(x:list int)=7",
    "our f(x:list (list int))=7",
    "our f(x:list int -> int)=7",
    "our f(x:std::prelude::ref _ str)=7",
    "enum choice {tag int int,wait}",
    "type ints=list int\nour f(x:ints)=7",
    "mod owner:\n    pub struct int 'a {v:'a}\nour f(x:owner::int str)=7",
    "struct wrap 'f 'a {v:'f 'a}\nour f(x:wrap list int)=7",
    "my type t=int\nour enum e:\n    c list t",
]
# Opening this partial nominal constructor in a separate authored module
# is already unsupported, independently of the value-site arity check.
ENTRY_GOOD = [
    "struct pair 'a 'b {l:'a,r:'b}\nstruct wrap 'f 'a {v:'f 'a}\n"
    "our f(x:wrap (pair str) int)=7",
]


GOOD_TYPES = [
    "list int -> int",
    "list (list int) -> int",
    "(list int -> ['e] int) -> int",
    "ref 'e str -> int",
    None,  # the enum declaration exports no value binding
    "list int -> int",
    "owner::int str -> int",
    "wrap list int -> int",
    None,  # Preserve the existing positional enum declaration.
    "wrap (pair str) int -> int",
]


def observed(cli, flags, root):
    p = subprocess.run(
        [str(cli), *flags, "main.yu"], cwd=root, text=True, capture_output=True,
        env={**os.environ, "YULANG_CACHE": "off"}, timeout=20,
    )
    return {"rc": p.returncode, "out": p.stdout, "err": p.stderr.replace(str(root) + os.sep, "")}


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("candidate", type=lambda s: Path(s).resolve())
    arg.add_argument("--before", type=lambda s: Path(s).resolve())
    arg.add_argument("--json", type=Path, help="write all CLI observations, including failures")
    args = arg.parse_args()
    records, failures = [], []
    for linked in [False, True]:
        cases = [(s, span, 'Arity', None) for s, span in BAD]
        cases.extend((s, "missing", 'Unknown("missing")', None) for s in UNKNOWN)
        controls = GOOD if linked else GOOD + ENTRY_GOOD
        for i, source in enumerate(controls):
            scheme = GOOD_TYPES[i]
            if linked and scheme == "wrap list int -> int":
                scheme = "model::wrap list int -> int"
            elif linked and scheme:
                scheme = scheme.replace("owner::", "model::owner::")
            binding = "model::f" if linked else "f"
            types = f"{binding}: {scheme}\n" if scheme else ""
            cases.append((source, None, None, types))
        for decl, bad, cause, types in cases:
            with TemporaryDirectory() as folder:
                root = Path(folder)
                owner = "model.yu" if linked else "main.yu"
                source = decl + "\n" if linked else decl + "\nsay 3\n"
                (root / owner).write_text(source, encoding="utf-8")
                if linked:
                    (root / "main.yu").write_text("mod model;\nsay 3\n", encoding="utf-8")
                for flags in [["check", "--types-full"], ["run", "--print-roots"]]:
                    after = observed(args.candidate, flags, root)
                    before = observed(args.before, flags, root) if args.before else None
                    rec = dict(owner=owner, source=source, command=flags, before=before, after=after)
                    records.append(rec)
                    if bad:
                        start = len(source[:source.index(bad)].encode("utf-8"))
                        line = after["err"].splitlines()
                        ok = (after["rc"] == 1 and not after["out"] and line
                              and re.fullmatch(
                                  rf"{re.escape(owner)}:{start}\.\.\d+: {re.escape(cause)}",
                                  line[0],
                              )
                              and (cause == "Arity" or before is None or before == after))
                    else:
                        expected = types if flags[0] == "check" else "3\nrun roots [()]\n"
                        # A linked higher constructor must expose the same
                        # declaration-specific kind as the entry declaration.
                        restored = linked and flags[0] == "check" and types == "model::f: model::wrap list int -> int\n"
                        baseline = {"rc": 0, "out": "model::f: …\n", "err": ""}
                        ok = (after == {"rc": 0, "out": expected, "err": ""}
                              and (before is None or before == after or (restored and before == baseline)))
                    if not ok:
                        failures.append(rec)
    raw = json.dumps(records, ensure_ascii=False, indent=2) + "\n"
    if args.json:
        args.json.write_text(raw, encoding="utf-8")
    elif args.before:
        print(raw, end="")
    if failures:
        raise SystemExit(json.dumps(failures, ensure_ascii=False, indent=2))
    print(f"PASS {len(records)} entry/linked CLI observations")


if __name__ == "__main__":
    main()
