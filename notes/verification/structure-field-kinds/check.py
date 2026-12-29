"""Exercise declared and field-local kind scope through the shipped CLI."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("candidate", type=lambda p: Path(p).resolve())
    ap.add_argument("--before", type=lambda p: Path(p).resolve())
    ap.add_argument("--json", type=Path)
    args = ap.parse_args()
    cases = json.loads(Path(__file__).with_name("cases.json").read_text())
    report = []
    failures = []
    for label, declaration, accepted in cases:
        for linked in (False, True):
            with tempfile.TemporaryDirectory() as tmp:
                folder = Path(tmp)
                owner = "child.yu" if linked else "main.yu"
                source = "// 型 🦋\n" + declaration + ("\n" if linked else "\nsay 3\n")
                (folder / owner).write_text(source)
                if linked:
                    (folder / "main.yu").write_text("mod child;\nsay 3\n")
                for flags in (["check", "--types-full"], ["run", "--print-roots"]):
                    def observe(cli):
                        p = subprocess.run([cli, *flags, "main.yu"], cwd=tmp,
                            capture_output=True, text=True, timeout=30,
                            env={**os.environ, "YULANG_CACHE": "off"})
                        return [p.returncode, p.stdout, p.stderr.replace(tmp+os.sep, "")]
                    after = observe(args.candidate)
                    before = observe(args.before) if args.before else None
                    rc, out, err = after
                    ok = ((rc == 0 and not err and (flags[0] == "check" or out == "3\nrun roots [()]\n"))
                        if accepted else
                        (rc == 1 and not out and err.startswith(owner+":") and "InconsistentKinds" in err))
                    row = dict(label=label, linked=linked, flags=flags, before=before, after=after)
                    report.append(row)
                    if not ok:
                        failures.append(row)
    if args.json:
        args.json.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    if failures:
        raise SystemExit(json.dumps(failures, indent=2, ensure_ascii=False))
    print(f"PASS {len(report)} structure field kind CLI observations")

if __name__ == "__main__":
    main()
