"""Check mixed nominal argument columns on the real CLI."""
import argparse
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("candidate", type=lambda s: Path(s).resolve())
p.add_argument("--before", type=lambda s: Path(s).resolve())
p.add_argument("--json", type=Path)
a = p.parse_args()
cases = json.loads(Path(__file__).with_name("cases.json").read_text())
rows = []
failures = []
for case in cases:
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "main.yu"
        path.write_text(case["source"] + "\n")
        for mode in (["check", "--types-full"], ["run", "--print-roots"]):
            def call(cli):
                r = subprocess.run([str(cli), *mode, str(path)], cwd=tmp,
                                   capture_output=True, text=True, timeout=30)
                return [r.returncode, r.stdout, r.stderr.replace(tmp + "/", "")]
            now = call(a.candidate)
            before = call(a.before) if a.before else None
            rc, out, err = now
            if case.get("reject"):
                ok = rc == 1 and not out and bool(err)
            elif mode[0] == "check":
                ok = rc == 0 and not err and "…" not in out and all(
                    f"{name}: {ty}" in out.splitlines() for name, ty in case.get("types", {}).items())
            else:
                ok = rc == 0 and not err and out == case["stdout"] + "run roots [()]\n"
            row = dict(label=case["label"], mode=mode, before=before, after=now)
            rows.append(row)
            if not ok:
                failures.append(row)
if a.json:
    a.json.write_text(json.dumps(rows, ensure_ascii=False, indent=2) + "\n")
if failures:
    raise SystemExit(json.dumps(failures, ensure_ascii=False, indent=2))
print(f"PASS {len(rows)} mixed nominal CLI observations")
