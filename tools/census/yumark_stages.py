"""Measure one printed manuscript, optionally comparing two templates or binaries with identical PDF output."""
import argparse
import json
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

STAGES = ("math_fonts", "input", "prelude", "compile", "execute", "references",
          "cleanup", "scene", "body_fonts", "lines", "pagination", "drawing", "pdf", "write")


TEMPLATE = Path(__file__).resolve().parents[2] / "notes/verification/yumark-math-script.yu"


def manuscript(template, count):
    header, marker, _ = template.read_text(encoding="utf-8").partition("\n...\n")
    if not marker:
        raise ValueError(f"no manuscript delimiter in {template}")
    return (header + marker + "$$x^2+1$$\n\n" * count).encode()


def render(binary, math, body, root, data, timed):
    source, pdf = root / "paper.yu", root / "paper.pdf"
    source.write_bytes(data)
    pdf.unlink(missing_ok=True)
    args = ["--flow", source, pdf, "𝑥+12", math, body]
    cmd = [binary] + (["--timings"] if timed else []) + args
    start = time.monotonic_ns()
    result = subprocess.run(cmd, text=True, capture_output=True, timeout=100)
    elapsed = time.monotonic_ns() - start
    if result.returncode:
        raise RuntimeError(result.stderr)
    content = pdf.read_bytes()
    reports = [line.removeprefix("timings_ns ") for line in result.stderr.splitlines()
               if line.startswith("timings_ns ")]
    if not timed:
        assert content.startswith(b"%PDF") and not reports
        return content, None
    [report] = reports
    pairs = json.loads(report)
    assert tuple(k for k, _ in pairs) == STAGES
    assert all(isinstance(v, int) and v >= 0 for _, v in pairs)
    row = dict(pairs)
    row["total"] = sum(row.values())
    row["wall"] = elapsed
    return content, row


def run(binary, math, body, count, root, baseline=None, warm_pdf=None, baseline_binary=None):
    versions = {}
    if baseline or baseline_binary:
        versions["baseline"] = (baseline_binary or binary, manuscript(baseline or TEMPLATE, count))
    versions["current"] = (binary, manuscript(TEMPLATE, count))
    samples = {name: [] for name in versions}
    start = time.monotonic()
    if warm_pdf:
        expected = warm_pdf.read_bytes()
        assert expected.startswith(b"%PDF")
    else:
        expected = None
        for executable, data in versions.values():
            content, _ = render(executable, math, body, root, data, False)
            if expected is None:
                expected = content
            assert content == expected, "plain runs disagree"
    for i in range(3):
        for name in (reversed(versions) if i % 2 else versions):
            executable, data = versions[name]
            content, row = render(executable, math, body, root, data, True)
            if content != expected:
                raise ValueError(f"{name} render {i + 1} changed the document")
            samples[name].append(row)
    print(f"{count} formulas, {len(expected)} PDF bytes")
    plain = 0 if warm_pdf else len(versions)
    print(f"{plain} plain + {3*len(versions)} timed renders in {time.monotonic()-start:.2f} s, identical output")
    for name, rows in samples.items():
        print(f"{name}, {len(versions[name][1])} source bytes")
        print("stage          median ms     min ms     max ms")
        for key in rows[0]:
            ms = [row[key] / 1e6 for row in rows]
            print(f"{key:13} {statistics.median(ms):10.3f} {min(ms):10.3f} {max(ms):10.3f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("math_font")
    parser.add_argument("body_font")
    parser.add_argument("--count", type=int, default=100, choices=(100, 1000, 10000))
    parser.add_argument("--baseline-template", type=Path,
                        help="compare the current template with an earlier .yu template")
    parser.add_argument("--baseline-binary", type=Path,
                        help="run the baseline with an earlier math_pdf binary")
    parser.add_argument("--warm-pdf", type=Path,
                        help="use a PDF from prior warm-ups instead of running them again")
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        run(opts.binary, opts.math_font, opts.body_font, opts.count, Path(tmp),
            opts.baseline_template, opts.warm_pdf, opts.baseline_binary)
