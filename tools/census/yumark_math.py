"""Verify the parsed MathML and optionally the actual alignment in Chromium."""
import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from xml.etree import ElementTree


SAMPLE = Path(__file__).resolve().parents[2] / "examples/yumark_math.yu"
MATH = "{http://www.w3.org/1998/Math/MathML}"


def geometry(browser, html):
    # Dump coordinates from the rendered document rather than assuming
    # that the browser supports a particular MathML attribute.
    probe = """<script>
    const signs = [...document.querySelectorAll('mtable mo')]
        .filter(el => el.textContent === '=').map(el => el.getBoundingClientRect());
    document.title = JSON.stringify(signs.map(r => [r.left, r.top, r.bottom]));
    </script>"""
    with TemporaryDirectory(dir=Path.home() / ".cache") as tmp:
        page = Path(tmp, "math.html")
        page.write_text(html + probe, encoding="utf-8")
        result = subprocess.run([
            browser, "--headless", "--disable-gpu", "--no-first-run",
            "--disable-background-networking", "--window-size=860,650",
            f"--user-data-dir={tmp}/profile", "--dump-dom", page.as_uri(),
        ], check=True, capture_output=True, timeout=30)
    title = re.search(rb"<title>(.*?)</title>", result.stdout)
    first, second = json.loads(title[1])
    assert abs(first[0] - second[0]) < 0.1 and first[2] < second[1], (first, second)
    print("Aligned equals signs in separate rows at x =", first[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("--browser", help="Chromium executable for the geometry test")
    args = parser.parse_args()
    html = subprocess.check_output([args.binary, "run", SAMPLE], encoding="utf-8")
    inline, vector, total, aligned = [
        ElementTree.fromstring(fragment)
        for fragment in re.findall(r"<math .*?</math>", html, re.DOTALL)
    ]
    assert inline.get("display", "inline") == "inline"
    for formula in (inline, vector, total, aligned):
        assert formula.tag == MATH + "math"
    for formula in (vector, total, aligned):
        assert formula.get("display") == "block"
    assert "".join(inline.itertext()) == "‖x‖2"
    assert "".join(vector.itertext()) == "x∈ℝn"
    assert "".join(total.itertext()) == "‖x‖2=∑i=1nxi2"
    rows = aligned.findall(f"{MATH}mtable/{MATH}mtr")
    assert len(rows) == 2
    for row, op in zip(rows, ("mfrac", "msqrt")):
        left, right = row.findall(MATH + "mtd")
        assert "".join(left.itertext()).endswith("(x)")
        assert "".join(right.itertext()).startswith("=")
        assert right.find(f".//{MATH}{op}") is not None
    print("Inline, standalone, forced display and aligned MathML passed.")
    if args.browser:
        geometry(args.browser, html)


if __name__ == "__main__":
    main()
