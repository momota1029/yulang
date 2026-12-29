"""Preserve existing name and type behavior at ambiguous ordinary value sites."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check import observed

CASES = [
    "struct list {v:int}\nour f(x:list)=7",
    "struct array {v:int}\nour f(x:array)=7",
    "enum list {empty, full int}\nour f(x:list)=7",
    "struct list 'a 'b {l:'a,r:'b}\nstruct wrap 'f 'a {v:'f 'a}\nour f(x:wrap (list int) str)=7",
    "our f(x:list(int))=7",
    "struct pair 'a 'b {l:'a,r:'b}\nour f(x:pair(int,str))=7",
    "our f(x:{a:int,a:list})=7",
    "our f(x:{a:int,a:(list,int int)})=7",
    "our f(x:{a:int,a:(list,missing)})=7",
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda s: Path(s).resolve())
    parser.add_argument("before", type=lambda s: Path(s).resolve())
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    records = []
    for linked in (False, True):
        for declaration in CASES:
            with TemporaryDirectory() as folder:
                root = Path(folder)
                owner = "model.yu" if linked else "main.yu"
                (root / owner).write_text("// 型 🦋\n" + declaration + "\nsay 3\n")
                if linked:
                    (root / "main.yu").write_text("mod model;\nsay 3\n")
                for flags in (["check", "--types-full"], ["run", "--print-roots"]):
                    before = observed(args.before, flags, root)
                    after = observed(args.candidate, flags, root)
                    records.append(dict(source=declaration, owner=owner, flags=flags,
                                        before=before, after=after, same=before == after))
    if args.json:
        args.json.write_text(json.dumps(records,ensure_ascii=False,indent=2)+"\n")
    differences = [r for r in records if not r["same"]]
    if differences:
        raise SystemExit(json.dumps(differences,ensure_ascii=False,indent=2))
    print(f"PASS {len(records)} lexical/ambiguous type controls")


if __name__ == "__main__":
    main()
