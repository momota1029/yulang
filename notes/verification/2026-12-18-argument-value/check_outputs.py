"""Compare release builds on identical inputs without timing or network access."""
from collections import Counter
from pathlib import Path
import subprocess
import sys
import tempfile

from compile_scripts import inputs
from measure_phases import inputs as manuscripts


def output(program, *args):
    run = subprocess.run([program, *args], capture_output=True, stdin=subprocess.DEVNULL, timeout=30)
    return run.returncode, run.stdout, run.stderr


def check(before, after, math, body):
    counts = Counter()
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        files = inputs()
        assert len(files) == 40
        for file in files:
            for args in [
                ("check", "--types-full"),
                ("run", "--host", "mock-server", "--print-roots"),
                ("run", "--host", "unsupported", "--print-roots"),
            ]:
                a, b = [output(path / "yulang", *args, file) for path in (before, after)]
                assert a == b, (file, args, a[0], b[0], a[2][:256], b[2][:256])
                if "unsupported" in args:
                    assert a[0] in (0, 1), (file, args, a[2][:256])
                else:
                    assert a[0] == 0, (file, args, a[2][:256])
                counts[args[0] if args[0] == "check" else args[2], a[0]] += 1
        source = root / "input.yu"
        for bad in ["my x:int = true", "our f x = x + 1\nf false", "my x = nonexistent 2"]:
            source.write_text(bad)
            a, b = [output(p / "yulang", "check", "--types-full", source) for p in (before, after)]
            assert a == b and a[0] > 0 and a[2], bad
        source.write_text(manuscripts()["paper"])
        reports, pdfs = [], []
        for path in (before, after):
            pdf = root / "out.pdf"
            pdf.unlink(missing_ok=True)
            report = output(path / "examples/math_pdf", "--map", "--flow", source,
                            pdf, "𝑥𝑦+−=0123456789√()", math, body)
            assert report[0] == 0, report[2][:512]
            reports.append(report)
            pdfs.append(pdf.read_bytes())
        assert reports[0] == reports[1] and pdfs[0] == pdfs[1] and pdfs[0].startswith(b"%PDF")
        print(dict(counts), "3 diagnostics, source map and PDF agree", len(pdfs[0]), "PDF bytes")


if __name__ == "__main__":
    check(*map(Path, sys.argv[1:]))
