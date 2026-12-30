"""Direct versus grouped sole-rest binding through actual CLI entry points."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

GOOD = [
    ("our f ([..xs]:list int)=xs\nsay: f []\nsay: f [1,2]", "xs", "(xs)"),
    (r"my f = \([..xs])->xs" + "\nsay: f [3,4]", "xs", "((xs))"),
    ("my [..xs]={say 19; [5,6]}\nsay: xs", "xs", "(xs)"),
    ("our f (([..xs],y))=(xs,y)\nsay: f ([8,9],42)", "xs", "(xs)"),
    ("our f ([.._])=7\nsay: f {say 19; []}", "_", "(_)"),
    ("our f ([..xs]:list 'a) (x:'a)=(xs,x)\nsay: f [1,2] false", "xs", "(xs)"),
]
BAD = [
    ("our f ([..xs])=xs\nsay: f 8", "xs", "(xs)"),
    ("our f ([.._])=1\nsay: f false", "_", "(_)"),
    ("our f ([..xs]:list int)=xs\nsay: f [false]", "xs", "(xs)"),
    ("our f ([..xs])=xs\nsay: f []", "xs", "(xs,)"),
    ("our f ([..true])=1\nsay: f []", "true", "(true)"),
    ("our f ([..nil])=1\nsay: f []", "nil", "(nil)"),
    ("enum color = red | blue\nuse color::*\nour f ([..red])=1\nsay: f []", "red", "(red)"),
]


def observe(binary, source, linked, flags):
    with TemporaryDirectory() as td:
        root = Path(td)
        owner = "model.yu" if linked else "main.yu"
        (root / owner).write_text("// 型 🦋\n" + source + "\n")
        if linked:
            (root / "main.yu").write_text("mod model;\nsay 3\n")
        p = subprocess.run([str(binary), *flags, "main.yu"], cwd=root,
                           capture_output=True, text=True, timeout=20,
                           env={**os.environ, "YULANG_CACHE": "off", "YULANG_OFFLINE": "1"})
        return dict(rc=p.returncode, out=p.stdout,
                    err=p.stderr.replace(str(root) + os.sep, ""))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda p: Path(p).resolve())
    parser.add_argument("base", type=lambda p: Path(p).resolve())
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    records = []
    for linked in (False, True):
        for valid, cases in [(True, GOOD), (False, BAD)]:
            for direct, name, group in cases:
                grouped = direct.replace(".." + name, ".." + group, 1)
                for flags in (["check", "--types-full"], ["run", "--print-roots"]):
                    before = observe(args.base, direct, linked, flags)
                    before_group = observe(args.base, grouped, linked, flags)
                    after = observe(args.candidate, direct, linked, flags)
                    after_group = observe(args.candidate, grouped, linked, flags)
                    same = before == after
                    if valid:
                        passed = same and before["rc"] == 0 and after_group == after
                    else:
                        # Existing direct errors stay exact; a grouped negative
                        # must reject even if it reaches a different check.
                        passed = same and after_group["rc"] == 1 and not after_group["out"]
                    records.append(dict(owner="model" if linked else "entry",
                                        source=direct, grouped=grouped, flags=flags,
                                        before=before, before_group=before_group,
                                        after=after, after_group=after_group, passed=passed))
    if args.json:
        args.json.write_text(json.dumps(records, ensure_ascii=False, indent=2) + "\n")
    failed = [r for r in records if not r["passed"]]
    if failed:
        raise SystemExit(json.dumps(failed, ensure_ascii=False, indent=2))
    print(f"PASS {len(records)} direct/grouped paired observations")


if __name__ == "__main__":
    main()
