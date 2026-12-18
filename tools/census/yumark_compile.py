"""Compare initial compilation and three edits in six independent PDF sessions."""
import argparse
import json
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

from yumark_session import samples, timings


def session(binary, root, math, body, expected):
    source, output = root / "paper.yu", root / "paper.pdf"
    command = [binary, "--session", "--timings", "--map", "--flow", source, output,
               "𝑥𝑦+−=0123456789√()", math, body]
    elapsed = []
    with tempfile.TemporaryFile("w+t") as log, subprocess.Popen(
        command, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log,
    ) as process:
        for index, edit in enumerate(samples()):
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
    expected = {}
    versions = {"baseline": opts.baseline, "current": opts.current}
    measurements = {name: [] for name in versions}
    start = time.monotonic()
    for i in range(3):
        for name in (reversed(versions) if i % 2 else versions):
            rows = session(versions[name], root, opts.math, opts.body, expected)
            measurements[name].append(rows)
    print(f"6 sessions in {time.monotonic()-start:.2f}s, 100 formulas, "
          f"{(root / 'paper.yu').stat().st_size} input bytes, identical PDFs and maps")
    for name, groups in measurements.items():
        for stage in ("compile", "execute", "wall"):
            first = [rows[0][stage] for rows in groups]
            edits = [statistics.median(row[stage] for row in rows[1:]) for rows in groups]
            for phase, values in (("initial", first), ("edits", edits)):
                ms = [x / 1e6 for x in values]
                print(f"{name:8} {phase:7} {stage:7} median {statistics.median(ms):8.3f} ms "
                      + " ".join(f"{x:8.3f}" for x in ms))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("baseline", "current", "math", "body"):
        parser.add_argument(arg)
    with tempfile.TemporaryDirectory() as directory:
        compare(parser.parse_args(), Path(directory))
