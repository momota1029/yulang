"""Check the public option type through the CLI and the supported CPS cases."""
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

binary = Path(sys.argv[1]).resolve(strict=True)
cases = json.loads(Path(__file__).with_name("cases.json").read_text())
for case in cases:
    source = case["source"] + "\n"
    modes = [["check", "--types-full"], ["run"]]
    if case.get("cps", True):
        modes.append(["run", "--experimental-cps"])
    for mode in modes:
        result = subprocess.run([binary, *mode, "-"], input=source, capture_output=True,
                                text=True, timeout=30)
        actual = (result.returncode, result.stdout, result.stderr)
        if "error" in case:
            fragments = (case["error"],)
            if case["label"] == "module-shadow-rejects-standard":
                # The CLI run command reports a lowering failure with its
                # detailed incompatible shapes; check exposes the cause.
                detail = "type shape `opt` is not compatible with required shape `std::prelude::opt`"
                fragments = (detail, "InconsistentTypes" if mode[0] == "check"
                             else "compile error [yulang.lowering]")
            ok = (result.returncode == 1 and not result.stdout
                  and all(fragment in result.stderr for fragment in fragments))
        else:
            expected = ("".join(f"{k}: {v}\n" for k, v in case["types"].items())
                        if mode[0] == "check" else case["stdout"])
            ok = actual == (0, expected, "")
        if not ok:
            raise SystemExit(f"{case['label']} {mode}: {actual}")
# Exercise a loaded source file, not only an inline module declaration.
with TemporaryDirectory() as tmp:
    folder = Path(tmp)
    (folder / "child.yu").write_text(
        "pub keep(x:std::prelude::opt int):std::prelude::opt int=x\n")
    (folder / "main.yu").write_text("mod child;\nsay: child::keep (just 7)\n")
    for mode, expected in [(["check", "--types-full"], "child::keep: opt int -> opt int\n"),
                           (["run"], "just 7\n")]:
        result = subprocess.run([binary, *mode, "main.yu"], cwd=folder, capture_output=True,
                                text=True, timeout=30)
        actual = (result.returncode, result.stdout, result.stderr)
        if actual != (0, expected, ""):
            raise SystemExit(f"external module {mode}: {actual}")
print(f"PASS {len(cases)} option annotation programs and a loaded module")
