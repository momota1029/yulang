"""Run the generated scripts and compare actual standard output with their definitions."""
from pathlib import Path
import os
import subprocess
import sys

exe = Path(sys.argv[1]).resolve(strict=True)
cases = sorted(Path(sys.argv[2]).glob("*.yu"))
assert len(cases) == 25
env = dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off")
for path in cases:
    series, n = path.stem[:-3], int(path.stem[-3:])
    if series == "all":
        expected = "".join(f"{v}\n" for v in range(1, n + 1))
    elif series == "list":
        expected = f"{list(range(1, n + 1))}\n"
    else:
        assert series in {"one", "body", "owners"}
        expected = "1\n"
    result = subprocess.run([exe, "run", path], env=env, capture_output=True, timeout=60)
    assert result.returncode == 0, (path, result.stderr)
    assert result.stdout == expected.encode(), (path, result.stdout)
print(f"{len(cases)} scripts produced the expected output")
