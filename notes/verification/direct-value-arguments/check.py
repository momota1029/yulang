"""Check written heads and Type/Row witnesses of direct structure parameters."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

BOX = "struct box 'a {v:'a}\n"
CASES = [
    (BOX + "our f(x:box missing_type)=7", "missing_type"),
    (BOX + "our f(x:box ((missing_type int)))=7", "missing_type"),
    (BOX + "our f(x)=x as box (missing_type int)", "missing_type"),
    (BOX + "our f(x)=x as box (absent::t)", "absent::t"),
    (BOX + "our f((x:box (absent::t), y))=7", "absent::t"),
    (BOX + r"our f = \(x:box (absent::t)) -> 7", "absent::t"),
    (BOX + "our f(x:()->['e] int):box 'e=7", ("Row", "Type")),
    (BOX + "our f(x)=x as box (std::control::var::missing_type)", "::missing_type"),
    (BOX + "our f(x:box (list missing_type))=7", "missing_type"),
    (BOX + "our f(x)=x as box (list missing_type)", "missing_type"),
    (BOX + "our f(x:box (list (list missing_type)))=7", "missing_type"),
    (BOX + "our f(x:box (array missing_type))=7", "missing_type"),
    (BOX + "our f(x:box (box missing_type))=7", "missing_type"),
    (BOX + "our f(x:box (int,missing_type))=7", "missing_type"),
    (BOX + "our f(x:box {a?:int,a:missing_type})=7", "missing_type"),
    (BOX + "our f(x)=x as box (list (absent::t))", "absent::t"),
    (BOX + "our f(x)=x as box (list (std::control::var::missing_type))", "::missing_type"),
    (BOX + "our f((x:box (list missing_type),y))=7", "missing_type"),
    (BOX + r"our f=\(x:box (list missing_type))->7", "missing_type"),
    (BOX + "our f(x:box 'e,y:()->['e] int)=7", ("Type", "Row")),
    (BOX + "our f(y:()->['e] int,x:box ('e))=7", ("Row", "Type")),
    ("mod owner:\n    pub struct box 'a {v:'a}\nour f(x:owner::box missing_type)=7", "missing_type"),
    ("mod owner:\n    pub struct box 'a {v:'a}\nuse owner::box as cell\nour f(x:cell missing_type)=7", "missing_type"),
    ("mod owner:\n    pub struct box 'a {v:'a}\nour f(x:owner::box (list missing_type))=7", "missing_type"),
    ("mod owner:\n    pub struct box 'a {v:'a}\nuse owner::box as cell\nour f(x:cell (list missing_type))=7", "missing_type"),
    ("mod owner:\n    pub struct box 'a {v:'a}\nuse owner::box as list\n" + BOX + "our f(x:box (list missing_type))=7", "missing_type"),
    ("struct list 'a {v:'a}\nour f(x:list (missing_type int))=7", "missing_type"),
    ("struct array 'a {v:'a}\nour f(x:array (missing_type int))=7", "missing_type"),
    ("struct list 'a {v:'a}\n" + BOX + "our f(x:box (list missing_type))=7", "missing_type"),
    ("struct array 'a {v:'a}\n" + BOX + "our f(x:box (array missing_type))=7", "missing_type"),
    ("struct list 'a {v:'a}\nour f(x)=x as list (missing_type int)", "missing_type"),
    ("struct list 'a {v:'a}\nour f(x:list 'e,y:()->['e] int)=7", ("Type", "Row")),
    ("mod owner:\n    pub struct box 'a {v:'a}\nuse owner::box as list\nour f(x:list (missing_type int))=7", "missing_type"),
    ("struct list 'e {f:()->['e] int}\nour f(x:list 'e,y:()->['e] int)=7", None),
    (BOX + "our f(x:box 'a,y:()->['e] int)=7", None),
    (BOX + "our f(x:box _)=7", None),
    (BOX + "our f(x:box (list int))=7", None),
    (BOX + "our f(x:box (list _))=7", None),
    (BOX + "our f(x:box (list 'a))=7", None),
    (BOX + "our f(x:box (list (list int)))=7", None),
    (BOX + "our f(x:box (int,bool))=7", None),
    (BOX + "our f(x:box {a:int,a:missing_type})=7", None),
    (BOX + "our f(x)=x as box {a:int,a:missing_type}", None),
    (BOX + "our f(x:box (ref 'e int),y:()->['e] int)=7", None),
    ("struct list 'e {f:()->['e] int}\n" + BOX + "our f(x:box (list 'e),y:()->['e] int)=7", None),
    ("struct spare 'h 'a {v:'a}\n" + BOX + "our f(x:box (spare list int))=7", None),
    ("struct wrap 'h 'a {v:'h 'a}\n" + BOX + "our f(x:box (wrap list int))=7", None),
    ("type seq 'a=list 'a\n" + BOX + "our f(x:box (seq int))=7", None),
    ("mod owner:\n    pub type item=int\n" + BOX + "our f(x:box (list (owner::item)))=7", None),
    ("mod owner:\n    pub type item=int\n" + BOX + "our f(x:box (owner::item))=7", None),
    ("mod owner:\n    pub type item=int\n" + BOX + "our f(x)=x as box (owner::item)", None),
    ("struct spare 'x 'a {v:'a}\nour f(x:spare int int)=7", None),
    ("struct wrap 'h 'a {v:'h 'a}\nour f(x:wrap list int)=7", None),
    ("type seq 'a=list 'a\nour f(x:seq int)=7", None),
    (BOX + "our f(x:{a:int,a:box missing_type})=7", None),
]


def observe(cli, directory, flags):
    p = subprocess.run([cli, *flags, "main.yu"], cwd=directory, capture_output=True,
                       text=True, timeout=30, env={**os.environ, "YULANG_CACHE": "off"})
    return [p.returncode, p.stdout, p.stderr.replace(str(directory) + os.sep, "")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda s: Path(s).resolve())
    parser.add_argument("--before", type=lambda s: Path(s).resolve())
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    records, failures = [], []
    for linked in (False, True):
        for decl, expected in CASES:
            with TemporaryDirectory() as temp:
                root = Path(temp)
                owner = "child.yu" if linked else "main.yu"
                source = "// 検査 🦋\n" + decl + ("\n" if linked else "\nsay 3\n")
                (root / owner).write_text(source)
                if linked:
                    (root / "main.yu").write_text("mod child;\nsay 3\n")
                for flags in (["check", "--types-full"], ["run", "--print-roots"]):
                    after = observe(args.candidate, root, flags)
                    before = observe(args.before, root, flags) if args.before else None
                    rc, out, err = after
                    if expected is None:
                        ok = rc == 0 and not err and (flags[0] == "check" or out == "3\nrun roots [()]\n")
                        if linked and flags[0] == "check" and decl == "struct wrap 'h 'a {v:'h 'a}\nour f(x:wrap list int)=7":
                            # The linked higher-kind declaration identity was
                            # restored by the preceding correctness change.
                            ok = ok and out == "child::f: child::wrap list int -> int\n"
                            ok = ok and (before is None or before == after or before == [0, "child::f: …\n", ""])
                        else:
                            ok = ok and (before is None or before == after)
                    else:
                        raw = source.encode()
                        if isinstance(expected, str):
                            token = expected.encode()
                            start = raw.rindex(token)
                            end = start + len(token)
                            name = "absent" if expected == "absent::t" else "missing_type"
                            issue = f'Unknown("{name}")'
                        else:
                            first, start = raw.index(b"'e"), raw.rindex(b"'e")
                            end = start + 2
                            a, b = expected
                            issue = f'InconsistentKinds {{ expected: "{b}", actual: "{a}", first: {first}..{first+2} }}'
                        ok = rc == 1 and not out and err.splitlines()[:1] == [f"{owner}:{start}..{end}: {issue}"]
                    row = dict(owner=owner, flags=flags, source=source, before=before, after=after)
                    records.append(row)
                    if not ok:
                        failures.append(row)
    if args.json:
        args.json.write_text(json.dumps(records, indent=2, ensure_ascii=False) + "\n")
    if failures:
        raise SystemExit(json.dumps(failures, indent=2, ensure_ascii=False))
    print(f"PASS {len(records)} direct value argument CLI observations")


if __name__ == "__main__":
    main()
