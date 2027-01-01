"""Compare CLI output before the unused declarations finish checking."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

executable = Path(sys.argv[1]).resolve()
fixture = Path("crates/yu-core/tests/fixtures/grouped-arrow-formals.json")
with tempfile.TemporaryDirectory() as folder:
    path = Path(folder) / "arrow.yu"

    def call(*args):
        return subprocess.run([executable, *args, path], capture_output=True)

    for row in json.loads(fixture.read_text()):
        if "error" not in row:
            continue
        arrow = row["arrow"]
        for n in range(3):
            path.write_text(row["source"].replace("FORMAL", arrow))
            check, run = call("check", "--types-full"), call("run")
            assert check.returncode == run.returncode == 1
            assert check.stderr == run.stderr and b"InconsistentTypes" in run.stderr
            assert check.stdout == b""
            diagnostic = run.stderr.decode().replace(str(path), "arrow.yu").strip()
            print(row["name"], n, run.stdout, diagnostic)
            arrow = "(" + arrow + ")"
