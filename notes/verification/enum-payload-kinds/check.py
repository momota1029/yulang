"""Check both token spans before any output, including in an imported file."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

CASES = json.loads(Path(__file__).with_name("cases.json").read_text())


def run(cli, flags, cwd):
    p = subprocess.run(
        [str(cli), *flags, "main.yu"], cwd=cwd, capture_output=True, text=True,
        timeout=30, env={**os.environ, "YULANG_CACHE": "off", "YUAMI_CACHE": "off"},
    )
    return [p.returncode, p.stdout, p.stderr.replace(str(cwd) + os.sep, "")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda x: Path(x).resolve())
    parser.add_argument("--before", type=lambda x: Path(x).resolve())
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    records, failures = [], []
    for c in CASES:
        for linked in ([False, True] if c["linked"] else [False]):
            with TemporaryDirectory() as folder:
                root = Path(folder)
                owner = "model.yu" if linked else "main.yu"
                src = "// 型を検査 🦋\n" + c["header"] + "\n"
                if linked:
                    (root / "main.yu").write_text("mod model;\nsay 3\n")
                else:
                    src += c["entry"] + "\n"
                (root / owner).write_text(src)
                for flags in (["check", "--types-full"], ["run", "--print-roots"]):
                    after = run(args.candidate, flags, root)
                    before = run(args.before, flags, root) if args.before else None
                    if "/" in c["expect"]:
                        earlier, later = c["expect"].split("/")
                        raw = src.encode()
                        first = raw.index(b"'e", (raw.index(b"'e") + 2) if c["skip"] else 0)
                        second = raw.index(b"'e", first + 2)
                        expected = (f'{owner}:{second}..{second+2}: InconsistentKinds '
                                    f'{{ expected: "{later}", actual: "{earlier}", first: {first}..{first+2} }}')
                        ok = after[:2] == [1, ""] and after[2].splitlines()[:1] == [expected]
                    else:
                        number = "1" if c["name"] == "distinct names" else "3"
                        ok = (after[0] == 0 and not after[2] and
                              (flags[0] == "check" or after[1] == f"{number}\nrun roots [()]\n") and
                              (before is None or after == before))
                    record = dict(name=c["name"], owner=owner, flags=flags, before=before, after=after, ok=ok)
                    records.append(record)
                    if not ok:
                        failures.append(record)
    if args.json:
        args.json.write_text(json.dumps(records, ensure_ascii=False, indent=2) + "\n")
    if failures:
        raise SystemExit(json.dumps(failures, ensure_ascii=False, indent=2))
    print(f"PASS: {len(records)} CLI observations")


if __name__ == "__main__":
    main()
