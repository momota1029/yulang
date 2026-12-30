"""Check CLI exit status, type displays and diagnostics from the repository root."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

before, after = sys.argv[1:]
environment = dict(os.environ, YUAMI_CACHE="off")


def check(source, exit_code):
    for args in (["check"], ["check", "--types"]):
        def invoke(cli):
            result = subprocess.run(
                [cli, *args, source], capture_output=True, env=environment, timeout=150
            )
            if result.returncode != exit_code:
                raise RuntimeError(result)
            return result.stdout, result.stderr

        left, right = invoke(before), invoke(after)
        if left != right:
            raise RuntimeError(source, args, left, right)
        print(*args, Path(source).name, exit_code, len(left[0]), len(left[1]), flush=True)


for path in [
    Path(__file__).with_name("d10.yu"),
    "notes/verification/2026-12-30-embedded-headers/report.yu",
    "examples/stats/queue_lengths.yu",
    "examples/stats/stationarity.yu",
    "examples/bioc/pcatools.yu",
    "examples/yumark_article/en/main.yu",
    "examples/yumark_statistics/sunlight/main.yu",
]:
    check(path, 0)

with TemporaryDirectory() as directory:
    for filename, code, text in [
        ("warning.yu", 0, """struct user_id {raw:int}
cast(x:user_id): int = x.raw
my c = false
my x = if c: 1 else: user_id {raw:7}
my n:int = x
my y = x
pub echo a = a
n.say
"""),
        ("later.yu", 1, "my f x = g x\nmy g x = x + base\nsay: f 0\nmy base = 40+2"),
        ("unknown.yu", 1, "say 41\nmy invalid x = no_such_function x\n42"),
        ("typed.yu", 1, 'my keep (x:list int):list int = x\nsay: (keep [1],keep ["s"])'),
    ]:
        file = Path(directory) / filename
        file.write_text(text, encoding="utf-8")
        check(file, code)
