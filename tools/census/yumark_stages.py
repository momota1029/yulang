"""Measure one printed manuscript, checking every timed PDF against a plain run."""
import argparse
import json
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

STAGES = ("math_fonts", "input", "prelude", "compile", "execute", "references",
          "cleanup", "scene", "body_fonts", "lines", "pagination", "drawing", "pdf", "write")


def run(binary, math, body, count, root):
    template = Path(__file__).resolve().parents[2] / "notes/verification/yumark-math-script.yu"
    header, marker, _ = template.read_text(encoding="utf-8").partition("\n...\n")
    source, pdf = root / "paper.yu", root / "paper.pdf"
    source.write_text(header + marker + "$$x^2+1$$\n\n" * count, encoding="utf-8")
    args = ["--flow", source, pdf, "𝑥+12", math, body]
    start = time.monotonic()
    expected = None
    samples = []
    for timed in (False, True, True, True):
        pdf.unlink(missing_ok=True)
        cmd = [binary] + (["--timings"] if timed else []) + args
        result = subprocess.run(cmd, text=True, capture_output=True, timeout=100)
        if result.returncode:
            raise RuntimeError(result.stderr)
        content = pdf.read_bytes()
        reports = [line.removeprefix("timings_ns ") for line in result.stderr.splitlines()
                   if line.startswith("timings_ns ")]
        if not timed:
            assert content.startswith(b"%PDF") and not reports
            expected = content
            continue
        assert content == expected, "timing changed the document"
        [report] = reports
        pairs = json.loads(report)
        assert tuple(k for k, _ in pairs) == STAGES
        assert all(isinstance(v, int) and v >= 0 for _, v in pairs)
        row = dict(pairs)
        row["total"] = sum(row.values())
        samples.append(row)
    print(f"{count} formulas, {source.stat().st_size} bytes, {len(expected)} PDF bytes")
    print(f"1 plain + 3 timed renders in {time.monotonic()-start:.2f} s, identical output")
    print("stage          median ms     min ms     max ms")
    for key in samples[0]:
        ms = [row[key] / 1e6 for row in samples]
        print(f"{key:13} {statistics.median(ms):10.3f} {min(ms):10.3f} {max(ms):10.3f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("math_font")
    parser.add_argument("body_font")
    parser.add_argument("--count", type=int, default=100, choices=(100, 1000, 10000))
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        run(opts.binary, opts.math_font, opts.body_font, opts.count, Path(tmp))
