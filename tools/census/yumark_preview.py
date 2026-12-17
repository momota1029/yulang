"""Bundle an original manuscript and its mapped PDF as a local, offline proof."""
import base64
import json
from pathlib import Path
import subprocess
import sys

from pypdf import PdfReader


def bundle(mapping, pdf, output):
    table = json.loads(mapping.read_bytes())
    manuscript = Path(table["file"])
    raw = manuscript.read_bytes()
    pages = []
    for i, page in enumerate(PdfReader(pdf).pages, 1):
        image = subprocess.check_output(
            ["mutool", "draw", "-q", "-F", "png", "-r", "144", "-o", "-", pdf, str(i)]
        )
        pages.append([float(page.mediabox.width), float(page.mediabox.height),
                      base64.b64encode(image).decode("ascii")])
    entries = []
    for item in table["entries"]:
        span, rect = item["source"], item["placement"]
        if not (0 <= span["start"] < span["end"] <= len(raw) and 0 <= rect["page"] < len(pages)):
            raise ValueError("position outside the given source or PDF")
        entries.append([span["start"], span["end"], rect["page"],
                        rect["left"], rect["top"], rect["right"], rect["bottom"]])
    data = json.dumps([manuscript.name, raw.decode(), pages, entries], separators=(",", ":"))
    template = Path(__file__).with_name("yumark_preview.html").read_text()
    output.write_text(template.replace("/*DATA*/", data.replace("<", r"\u003c")))


if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("usage: yumark_preview.py MAP.json INPUT.pdf OUTPUT.html")
    bundle(*(Path(arg) for arg in sys.argv[1:]))
