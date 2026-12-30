"""Check the public minibatch module and one seeded update with the actual CLI."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent


def run(cli, command, folder):
    proc = subprocess.run(
        [cli, command, "main.yu"], cwd=folder,
        env={**os.environ, "YUAMI_CACHE": "off", "YULANG_CACHE": "off"},
        capture_output=True, text=True, timeout=60,
    )
    return dict(status=proc.returncode, stdout=proc.stdout, stderr=proc.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda path: Path(path).resolve())
    parser.add_argument("--before", type=lambda path: Path(path).resolve())
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    rows = []
    for name in ("import", "seeded"):
        source = (HERE / f"{name}.yu").read_text()
        stdout = (HERE / f"{name}.stdout").read_text()
        for command in ("check", "run"):
            row = dict(case=name, command=command)
            for key, cli in (("before", args.before), ("after", args.candidate)):
                if cli is not None:
                    with TemporaryDirectory() as tmp:
                        (Path(tmp) / "main.yu").write_text(source)
                        row[key] = run(cli, command, tmp)
            row["ok"] = row["after"] == dict(
                status=0, stdout=stdout if command == "run" else "", stderr=""
            )
            rows.append(row)
    if args.json:
        args.json.write_text(json.dumps(rows, indent=2) + "\n")
    failed = [row for row in rows if not row["ok"]]
    if failed:
        raise SystemExit(json.dumps(failed, indent=2))
    print(f"PASS: {len(rows)} CLI checks")


if __name__ == "__main__":
    main()
