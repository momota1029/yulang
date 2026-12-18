"""Compare every session response to a fresh math_pdf invocation on the same file."""

import argparse
import json
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import time
from typing import NamedTuple

from yumark_stages import STAGES, TEMPLATE, manuscript


def timings(log):
    for line in log.splitlines():
        if line.startswith("timings_ns "):
            values = dict(json.loads(line.removeprefix("timings_ns ")))
            assert tuple(values) == STAGES
            yield values


class Edit(NamedTuple):
    text: str
    hit: bool | None  # None expects a diagnostic.
    lines: int | None = None
    pages: int | None = None


def revisions(font, body, replacement):
    header, marker, _ = TEMPLATE.read_text(encoding="utf-8").partition("\n...\n")
    assert marker
    prefix = header + marker
    first = "前$x$後\n\n$$x^2+1$$\n\n固定の本文\n"
    longer = first.replace("前", "長い序文")
    changed = longer.replace("x^2+1", "y/2")
    yield Edit(prefix + first, False, 0)
    yield Edit(prefix + longer, True, 2)
    yield Edit(prefix + longer, True, 3)
    yield Edit(prefix + changed, True, 2)
    yield Edit(prefix + "\\missing()\n", None, 0)
    yield Edit(prefix + changed, True, 3)
    yield Edit(prefix + "序章\n\n" + changed, False, 3)
    yield Edit(prefix + changed, False, 3)
    yield Edit(prefix + changed.replace("固定の本文", "a" * 1200), None, 0)
    yield Edit(prefix + changed, True, None)
    # Same filename, different bytes. Neither switch may reuse a line.
    for face in [replacement, body]:
        shutil.copyfile(face, font)
        yield Edit(prefix + changed, True, 0)
    formula = '$$x=1 \\label("base")$$\n'
    page = '参照先は\\pageref("base")頁、式\\eqref("base")。\n\n'
    yield Edit(prefix + page + "序章\n\n" + formula, False, 0)
    spread = prefix + page + "本文\n" * 47 + "\n" + formula
    yield Edit(spread, True, 2)
    yield Edit("// revised header\n" + spread, False)

    # As in yumark_pages, force a break before each heading. Rebuilding a
    # changed program must still re-resolve the page slot in the cached text.
    book = prefix + r"""\my gap = para {align:"left",indent:0,before:510};
\my h name title = paragraph (section name title) gap;

参照先は\pageref("last")頁。

"""
    for page_count in (9, 10, 9):
        headings = "".join(f'\\h("s{n}","第{n}節")\n\n' for n in range(2, page_count))
        yield Edit(book + headings + r'\h("last","末尾")', False, pages=page_count)


def samples():
    base = manuscript(TEMPLATE, 100).decode()
    formula = "$$x^2+1$$\n\n"
    assert base.endswith(formula * 100)
    for i, expr in enumerate(["x^2+1", "y^2+1", "x^2+2", "y^2+2"]):
        source = base[:-50 * len(formula)] + "$$" + expr + "$$\n\n" + formula * 49
        yield Edit(source, i > 0, None if i else 0)


def compare(opts, root):
    source, font = root / "source.yu", root / "body.otf"
    output, fresh = root / "session.pdf", root / "fresh.pdf"
    shutil.copyfile(opts.body, font)
    timed = ["--timings"] if opts.measure else []
    args = [*timed, "--map", "--flow", source]
    fonts = ["𝑥𝑦+−=0123456789√()", opts.math, font]
    if not opts.measure:
        fonts += ["--body", opts.replacement]
    edits = samples() if opts.measure else revisions(font, opts.body, opts.replacement)
    elapsed, baseline = [], []
    previous = None
    previous_pages = None
    with tempfile.TemporaryFile("w+t") as log, subprocess.Popen(
        [opts.binary, "--session", *args, output, *fonts],
        text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log,
    ) as process:
        try:
            for i, edit in enumerate(edits):
                hit = edit.hit
                source.write_text(edit.text, encoding="utf-8")
                fresh.unlink(missing_ok=True)
                for incremental in ([False, True] if i % 2 else [True, False]):
                    if incremental:
                        start = time.monotonic_ns()
                        process.stdin.write("build\n")
                        process.stdin.flush()
                        response = process.stdout.readline()
                        elapsed.append(time.monotonic_ns() - start)
                        result = json.loads(response)
                    else:
                        start = time.monotonic_ns()
                        run = subprocess.run([opts.binary, *args, fresh, *fonts], text=True,
                                             capture_output=True, timeout=60)
                        wall = time.monotonic_ns() - start
                        if opts.measure and not run.returncode:
                            [row] = timings(run.stderr)
                            baseline.append(dict(row, wall=wall))
                assert result["ok"] == (run.returncode == 0) == (hit is not None), (
                    i, run.stderr[-500:], result.get("error"))
                if hit is None:
                    message = json.loads(run.stderr.removeprefix("Error: "))
                    assert result["error"] == message, (i, run.stderr)
                    assert output.read_bytes() == previous and not fresh.exists()
                    continue
                pdf = output.read_bytes()
                assert pdf.startswith(b"%PDF") and pdf == fresh.read_bytes(), i
                assert result["map"] == json.loads(run.stdout), i
                assert result["reused"] == hit, i
                count = result["reused_paragraphs"]
                assert edit.lines is None or count == edit.lines, (i, count, edit.lines)
                if edit.pages:
                    placements = result["map"]["entries"]
                    assert max(e["placement"]["page"] for e in placements) == edit.pages - 1
                    if previous_pages:
                        assert count > 0
                    previous_pages = edit.pages
                if opts.measure:
                    # Changed ink can leave an identical box for line breaking.
                    assert pdf != previous and (not hit or 99 <= count <= 100)
                previous = pdf
                print(f"edit {i}: code={hit} paragraphs={count}, {len(pdf)} bytes", flush=True)
        finally:
            process.stdin.close()
            process.wait(timeout=10)
        assert process.returncode == 0
        log.seek(0)
        reports = list(timings(log.read()))
    if opts.measure:
        print(f"100 formulas, {source.stat().st_size} source bytes")
        assert len(reports) == len(elapsed) == len(baseline) == 4
        updates = [dict(row, wall=wall) for row, wall in zip(reports, elapsed)]
        for name, results in [("batch", baseline), ("session", updates)]:
            print(f"{name} (ms)   median         min         max")
            for key in results[0]:
                ms = [row[key] / 1e6 for row in results[1:]]
                print(f"{key:13} {statistics.median(ms):10.3f} {min(ms):10.3f} {max(ms):10.3f}")


def linked(opts, root):
    # No source map. Edit only an imported module at the same path.
    header, marker, _ = TEMPLATE.read_text(encoding="utf-8").partition("\n...\n")
    source = root / "linked.yu"
    source.write_text('mod gallery;\nmy read_name () = gallery::name\n'
                      + header + marker + '本日は\\read_name()。\n', encoding="utf-8")
    output, fresh = root / "linked.pdf", root / "batch.pdf"
    fonts = ["𝑥𝑦+−=0123456789√()", opts.math, opts.body]
    previous = None
    with subprocess.Popen([opts.binary, "--session", "--flow", source, output, *fonts],
                          text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        try:
            for name in ("春", "夏"):
                (root / "gallery.yu").write_text(f'pub name = "{name}"\n', encoding="utf-8")
                proc.stdin.write("build\n")
                proc.stdin.flush()
                result = json.loads(proc.stdout.readline())
                assert result["ok"] and result["map"] is None and not result["reused"], result
                subprocess.run([opts.binary, "--flow", source, fresh, *fonts], check=True, timeout=60)
                pdf = output.read_bytes()
                assert pdf == fresh.read_bytes() and pdf != previous
                previous = pdf
        finally:
            proc.stdin.close()
            proc.wait(timeout=10)
        assert proc.returncode == 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("math")
    parser.add_argument("body")
    parser.add_argument("replacement")
    parser.add_argument("--measure", action="store_true")
    with tempfile.TemporaryDirectory() as directory:
        options = parser.parse_args()
        compare(options, Path(directory))
        if not options.measure:
            linked(options, Path(directory))
