"""Compare CLI results, including failing calls and actual TeX bytes. No timings."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[3]
before, after = (Path(arg).resolve() for arg in sys.argv[1:])
report = (Path(__file__).parent.parent / "2026-12-30-embedded-headers" / "report.yu").read_text()
paper = report.replace("use std::stats::*\n", "").replace("say: mean [1.0,3.0]", "say 91")
stats = "use std::stats::*\n"


def compare(name, *args, error=None, output=None):
    def run(binary):
        if output:
            output.unlink(missing_ok=True)
        result = subprocess.run(
            [binary, *args], cwd=root, env=dict(os.environ, YUAMI_CACHE="off"),
            capture_output=True, timeout=180,
        )
        if result.returncode != int(error is not None) or (error and error not in result.stderr):
            raise RuntimeError(name, result.returncode, result.stderr[:500])
        data = output.read_bytes() if output else None
        if output and not data:
            raise RuntimeError(name, "empty output")
        return result.stdout, result.stderr, data

    if run(before) != run(after):
        raise RuntimeError(name, "CLI results differ")
    print(name, flush=True)


with TemporaryDirectory() as directory:
    source = Path(directory) / "client.yu"
    tex = source.with_suffix(".tex")
    source.write_text(stats + "say: mean [1.0,3.0]\n")
    compare("mean", "run", source)
    compare("types", "check", "--types", source)
    source.write_text(stats + 'my fn x = mean [x,2]\nsay: fn "bad"\n')
    compare("invalid argument", "check", source, error=b"InconsistentTypes")
    source.write_text(stats + "my read x = mean [x,seed]\nmy seed = {say 37; 2+4}\nsay: read 2\n")
    compare("computed capture", "run", source)
    source.write_text(stats + "my bump n = {my $x = n; &x = $x+1; $x}\nsay: mean [bump 3,6]\n")
    compare("new binder", "run", source)
    source.write_text(stats + "use std::mark::format::*\nuse std::mark::html::*\n"
                      "use std::mark::math::*\nsay: mean [1,3]\n")
    compare("different environment", "check", source)
    for example in ["stats/queue_lengths", "stats/stationarity", "bioc/pcatools"]:
        compare(example, "run", f"examples/{example}.yu")
    for name, text in [("paper", paper), ("math", paper.replace("One test.", "$x=1$.")),
                       ("report", report)]:
        source.write_text(text)
        compare(name, source, "-o", tex, output=tex)
    for example in ["yumark_article/en", "yumark_statistics/sunlight"]:
        compare(example, "check", f"examples/{example}/main.yu")
