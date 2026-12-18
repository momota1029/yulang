"""Compare compilation and edits in six independent PDF sessions."""
import argparse
import json
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

from yumark_session import Edit, samples, timings


def distinct_edits(initial):
    """Replace all 100 formulas, then change only formula 51 three times."""
    header, marker, _ = initial.partition("\n...\n")
    assert marker
    formulas = [f"x^2+{i}" for i in range(100)]
    for expr in ("x^2+50", "y^2+50", "x^3+50", "y^3+50"):
        formulas[50] = expr
        yield Edit(header + marker + "".join(f"$${f}$$\n\n" for f in formulas), True)


def session(binary, root, math, body, expected, edits):
    source, output = root / "paper.yu", root / "paper.pdf"
    command = [binary, "--session", "--timings", "--map", "--flow", source, output,
               "𝑥𝑦+−=0123456789√()", math, body]
    elapsed = []
    with tempfile.TemporaryFile("w+t") as log, subprocess.Popen(
        command, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log,
    ) as process:
        for index, edit in enumerate(edits):
            source.write_text(edit.text, encoding="utf-8")
            output.unlink(missing_ok=True)
            start = time.monotonic_ns()
            process.stdin.write("build\n")
            process.stdin.flush()
            answer = process.stdout.readline()
            elapsed.append(time.monotonic_ns() - start)
            response = json.loads(answer)
            assert response["ok"] and response["reused"] == edit.hit, response.get("error")
            pdf = output.read_bytes()
            assert pdf.startswith(b"%PDF")
            image = pdf, response["map"]
            assert expected.setdefault(index, image) == image, (binary, index)
            if index:
                assert pdf != expected[index - 1][0]
        process.stdin.close()
        assert process.wait(timeout=10) == 0
        log.seek(0)
        rows = list(timings(log.read()))
    return [dict(row, wall=wall) for row, wall in zip(rows, elapsed, strict=True)]


def compare(opts, root):
    edits = list(samples())
    phases = {"initial": slice(0, 1), "edits": slice(1, len(edits))}
    if opts.distinct:
        switch = len(edits)
        edits.extend(distinct_edits(edits[0].text))
        phases.update(switch=slice(switch, switch + 1), distinct=slice(switch + 1, None))
    expected = {}
    versions = {"baseline": opts.baseline, "current": opts.current}
    measurements = {name: [] for name in versions}
    start = time.monotonic()
    for i in range(3):
        for name in (reversed(versions) if i % 2 else versions):
            rows = session(versions[name], root, opts.math, opts.body, expected, edits)
            measurements[name].append(rows)
    sizes = ", ".join(map(str, sorted({len(edit.text.encode()) for edit in edits})))
    print(f"6 sessions in {time.monotonic()-start:.2f}s, 100 formulas, "
          f"{sizes} input bytes, identical PDFs and maps")
    for name, groups in measurements.items():
        for stage in ("compile", "execute", "wall"):
            for phase, window in phases.items():
                values = [statistics.median(row[stage] for row in rows[window]) for rows in groups]
                ms = [x / 1e6 for x in values]
                print(f"{name:8} {phase:7} {stage:7} median {statistics.median(ms):8.3f} ms "
                      + " ".join(f"{x:8.3f}" for x in ms))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("baseline", "current", "math", "body"):
        parser.add_argument(arg)
    parser.add_argument("--distinct", action="store_true",
                        help="also switch to 100 different formulas and edit one in the same session")
    with tempfile.TemporaryDirectory() as directory:
        compare(parser.parse_args(), Path(directory))
