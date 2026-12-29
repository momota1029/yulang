"""Check dormant local value signatures through entry and linked CLI sources."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check import observed

BAD = [
    ("our f()={my plain=42;my g(x:int int)=7;plain}", "int int"),
    ("our f()={my plain=42;my g(x:list)=7;plain}", "list"),
    ("our f()={my plain=42;my g=\\(x:int int)->7;plain}", "int int"),
    ("our f()={my plain=42;my z:int int=7;plain}", "int int"),
]
GOOD = [
    ("our f()={my plain=42;my g(x:list int)=7;plain}", "() -> int"),
    ("our f()={my plain=42;my g=\\(x:int)->7;plain}", "() -> int"),
    ("type values=list int\nour f(x:values)=7", "list int -> int"),
    ("type values=array any\nour f(x:values)=7", "array any -> int"),
    ("type values=list any\nour f(x:values)=7", "list any -> int"),
    ("mod owner:\n    pub type any=int\nour f(x:owner::any)=7", "int -> int"),
]
UNKNOWN = "our f()={my plain=42;my g(x:(list,missing))=7;plain}"


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("candidate", type=lambda s: Path(s).resolve())
    arg.add_argument("--before", type=lambda s: Path(s).resolve())
    arg.add_argument("--json", type=Path)
    args = arg.parse_args()
    cases = [(s, span, "Arity", None) for s, span in BAD]
    cases += [(s, None, None, scheme) for s, scheme in GOOD]
    cases.append((UNKNOWN, "missing", 'Unknown("missing")', None))
    records, failures = [], []
    for linked in (False, True):
        for decl, site, cause, scheme in cases:
            with TemporaryDirectory() as folder:
                root = Path(folder)
                owner = "model.yu" if linked else "main.yu"
                source = "// 型 🦋\n" + decl + ("\n" if linked else "\nsay 3\n")
                (root / owner).write_text(source, encoding="utf-8")
                if linked:
                    (root / "main.yu").write_text("mod model;\nsay 3\n", encoding="utf-8")
                for flags in (["check", "--types-full"], ["run", "--print-roots"]):
                    after = observed(args.candidate, flags, root)
                    before = observed(args.before, flags, root) if args.before else None
                    rec = dict(owner=owner, source=source, command=flags,
                               before=before, after=after)
                    records.append(rec)
                    if site:
                        start = len(source[:source.index(site)].encode("utf-8"))
                        end = start + len(site.encode("utf-8"))
                        expected = dict(rc=1, out="", err=f"{owner}:{start}..{end}: {cause}\n")
                    else:
                        name = "model::f" if linked else "f"
                        out = f"{name}: {scheme}\n" if flags[0] == "check" else "3\nrun roots [()]\n"
                        expected = dict(rc=0, out=out, err="")
                    if after != expected or (cause != "Arity" and before is not None and before != after):
                        failures.append(rec)
    if args.json:
        args.json.write_text(json.dumps(records, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    if failures:
        raise SystemExit(json.dumps(failures, ensure_ascii=False, indent=2))
    print(f"PASS {len(records)} local annotation CLI observations")


if __name__ == "__main__":
    main()
