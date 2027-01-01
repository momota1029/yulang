"""Check the two bundled namespace boundaries in an actual Yuami CLI."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

cases = json.loads(Path(__file__).with_name("cases.json").read_text())
cli = Path(sys.argv[1]).resolve()
prefix = "// 型 🦋\n"
count = 0
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    env = {**os.environ, "YULANG_CACHE": "off", "YULANG_OFFLINE": "1"}
    for case in cases:
        source = prefix + case["source"] + "\n"
        bad = case.get("bad")
        # Linked files exercise lookup and diagnostic ownership across modules.
        for linked in ([False, True] if bad else [False]):
            file = "child.yu" if linked else "main.yu"
            (root / file).write_text(source)
            if linked:
                (root / "main.yu").write_text("mod child;\nsay 3\n")
            modes = [["check", "--types-full"], ["run"]]
            # Failures are in ordinary name resolution, before either executor.
            if bad:
                modes.append(["run", "--experimental-cps"])
            for mode in modes:
                r = subprocess.run([cli, *mode, "main.yu"], cwd=root, env=env,
                                   text=True, capture_output=True, timeout=40)
                if bad:
                    token = ("::" + bad).encode()
                    start = source.encode().index(token)
                    err = f'{file}:{start}..{start+len(token)}: Unknown("{bad}")'
                    ok = r.returncode != 0 and not r.stdout and err in r.stderr
                else:
                    ok = r.returncode == 0 and (mode[0] == "check" or r.stdout == case["out"])
                assert ok, (source, file, mode, r.returncode, r.stdout, r.stderr)
                count += 1
print(f"{count} CLI observations passed")
