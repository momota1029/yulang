"""Check a real Yumark PDF with MuPDF, Poppler and pypdf (see examples/README.md)."""
import argparse
import io
import json
from pathlib import Path
import re
import subprocess
import tempfile
from xml.etree import ElementTree

from pypdf import PdfReader


ROOT = Path(__file__).resolve().parents[2]
SAMPLE = ROOT / "examples/yumark_paper.yu"


def paragraphs(data):
    stream = io.BytesIO(data)
    while header := stream.readline():
        yield stream.read(int(header)).decode()
        assert stream.read(1) == b"\n"


def inspect(path):
    data = subprocess.check_output(["mutool", "draw", "-q", "-F", "stext", "-o", "-", path])
    result = []
    for page in ElementTree.fromstring(data).findall("page"):
        lines = []
        for line in page.iter("line"):
            chars = list(line.iter("char"))
            text = "".join(c.get("c") for c in chars)
            lines.append((text, tuple(map(float, line.get("bbox").split())), float(chars[0].get("y"))))
        result.append(lines)
    return result


def links(pdf):
    return [[a.get_object() for a in page.get("/Annots", [])] for page in pdf.pages]


def compact(text):
    # Extractors can collapse spaces and synthesize line separators.
    return "".join(text.split())


def check_sample(pdf, options, flow):
    reader = PdfReader(pdf)
    assert len(reader.pages) == 2
    fonts = subprocess.check_output(["pdffonts", pdf], text=True)
    assert re.search(r"IPAexMincho.*yes\s+yes\s+yes", fonts), fonts
    settings = options["settings"]
    body = []
    pages = inspect(pdf)
    for i, lines in enumerate(pages):
        title, *content, folio = lines
        assert compact(title[0]) == compact(settings["running_title"])
        assert title[1][3] < settings["margin_y"]
        assert folio[0] == str(i + 1) and folio[1][1] > settings["height"] - settings["margin_y"]
        last = 0
        for text, (x, top, right, bottom), baseline in content:
            assert settings["margin_x"] - .1 <= x < right <= settings["width"] - settings["margin_x"] + .1
            assert settings["margin_y"] <= top < bottom <= settings["height"] - settings["margin_y"]
            assert top > last
            last = bottom
            row = (baseline - content[0][2]) / settings["leading"]
            assert abs(row - round(row)) < .001
            body.append(text)
    assert compact("".join(body)) == compact("".join(paragraphs(flow)))
    assert "17、次の配置は9" in compact("".join(body))
    first, second = links(reader)
    assert not first and len(second) == 2
    label = options["links"][0]
    selected = list(paragraphs(flow))[label["paragraph"]].encode()
    assert selected[label["bytes"]["start"]:label["bytes"]["end"]].decode() == "Yumark の改行と改ページの仕様"
    for link, (_, box, baseline) in zip(second, pages[1][-3:-1], strict=True):
        assert link["/Subtype"] == "/Link" and link["/A"]["/S"] == "/URI"
        assert link["/A"]["/URI"] == label["uri"]
        left, low, right, high = link["/Rect"]
        assert low < settings["height"] - baseline < high
        assert box[0] - .1 <= left < right <= box[2] + .1
    return pages


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("yulang", "typeset", "ipaex_mincho", "dejavu_sans"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    flow = subprocess.check_output([args.yulang, "run", "--host", "native", SAMPLE])
    options = json.loads(SAMPLE.with_suffix(".json").read_text())
    with tempfile.TemporaryDirectory() as tmp:
        config = Path(tmp) / "input.json"
        output = Path(tmp) / "output.pdf"

        def run(data, opts, error=None, font=args.ipaex_mincho):
            output.unlink(missing_ok=True)
            config.write_text(json.dumps(opts))
            proc = subprocess.run([args.typeset, "--pdf", font, config, output],
                                  input=data, capture_output=True)
            if error:
                assert proc.returncode == 1 and error in proc.stderr.decode(), proc.stderr
                assert not output.exists()
            else:
                assert proc.returncode == 0, proc.stderr
            return output

        pages = check_sample(run(flow, options), options, flow)
        original = output.read_bytes()
        assert run(flow, options).read_bytes() == original
        assert inspect(run(flow, {"settings": options["settings"]})) == pages

        def link(start, end, uri="https://example.org/"):
            return {"paragraph": 0, "bytes": {"start": start, "end": end}, "uri": uri}

        # Four forced lines. A single range crosses a page boundary.
        split = {"settings": {"height": 40, "margin_y": 0, "folios": False},
                 "links": [link(2, 5)]}
        assert list(map(len, links(PdfReader(run(b"7\na\nb\nc\nd\n", split))))) == [1, 1]
        run("1\nx\n7\n文😀\n".encode(), {}, 'missing glyph for "😀" in paragraph 2 at bytes 3..7')
        run(b"2\nfi\n", {"links": [link(1, 2)]}, "byte 1", args.dejavu_sans)
        run(b"2\nfi\n", {"links": [link(0, 2)]}, font=args.dejavu_sans)
        run(b"1\nx\n", {"links": [link(0, 1, "http://example.org")]}, "HTTPS")
        run("3\n字\n".encode(), {"links": [link(0, 1)]}, "UTF-8")
        run(flow, {"settings": {"size": 0}}, "Geometry")
        run(b"", {}, "Empty")
        # At 11 pt AV fits a 15 pt measure thanks to kerning. AA does not.
        narrow = {"settings": {"width": 35, "margin_x": 10, "folios": False}}
        run(b"2\nAV\n", narrow, font=args.dejavu_sans)
        run(b"2\nAA\n", narrow, "TooWide", args.dejavu_sans)
    print("PDF text, positions, font, links, reproducibility and diagnostics passed.")


if __name__ == "__main__":
    main()
