"""Cross-check the optional ordered source map against the actual PDF."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from xml.etree import ElementTree

from yumark_pdf import SAMPLE


def render(binary, font, config, source, output, flow, error=None):
    command = [binary, "--pdf", font, config, output]
    output.unlink(missing_ok=True)
    result = subprocess.run([*command, "--ordered-map", source], input=flow, capture_output=True)
    if error:
        assert result.returncode == 1 and error in result.stderr, result.stderr
        assert not result.stdout and not output.exists()
        return
    assert result.returncode == 0, result.stderr
    data = json.loads(result.stdout)
    assert data["file"] == str(source)
    mapped = output.read_bytes()
    subprocess.run(command, input=flow, check=True)
    assert mapped == output.read_bytes()
    return data["entries"]


def check_window(entries, source, pdf):
    xml = subprocess.check_output(["mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf])
    seen = set()
    lookup = iter(entries)
    for page, paper in enumerate(ElementTree.fromstring(xml).findall("page")):
        for row, line in enumerate(list(paper.iter("line"))[1:-1]):
            for char in line.iter("char"):
                entry = next(lookup)
                p = entry["placement"]
                assert (page, row) == (p["page"], p["row"])
                assert abs(float(char.get("x")) - p["left"]) < .01
                assert p["top"] < float(char.get("y")) < p["bottom"]
                assert p["left"] < p["right"]
                span = entry["source"]
                original = source[span["start"]:span["end"]].decode()
                if entry["kind"] == "embedding":
                    assert original == ("\\heading1;" if page == 0 else "\\heading2;")
                else:
                    assert entry["kind"] == "literal" and original == char.get("c")
                if p["paragraph"] == 2:
                    seen.add(page)
    assert next(lookup, None) is None and seen == {0, 1}


def main(yulang, binary, japanese, latin):
    with tempfile.TemporaryDirectory() as tmp:
        pdf = Path(tmp) / "out.pdf"
        window = SAMPLE.with_name("yumark_window.yu")
        command = [binary, japanese, window.with_suffix(".json"), window, pdf]
        flow = subprocess.check_output([yulang, "run", "--host", "native", window])
        entries = render(*command, flow)
        check_window(entries, window.read_bytes(), pdf)
        # Move the manuscript behind the commands and the reader into
        # a library. Positions must now point into the new file tail.
        before, rest = window.read_text().split("our doc = '{")
        body, after = rest.split("}\n\nour layout () = doc ")
        book = pdf.with_name("book.yu")
        book.with_name("commands.yu").write_text(
            "pub build f = f.render (manuscript::get())\n"
        )
        book.write_text(
            "mod commands;\n" + before + "our layout () = commands::build " + after
            + "\n...\n" + body + "\n"
        )
        built = subprocess.check_output([yulang, "run", "--host", "native", book])
        assert built == flow
        previous = pdf.read_bytes()
        linked = render(binary, japanese, window.with_suffix(".json"), book, pdf, built)
        assert previous == pdf.read_bytes()
        check_window(linked, book.read_bytes(), pdf)
        render(*command, flow.replace("小鳥".encode(), "子猫".encode()), b"differs")
        render(*command, flow + b"P\n1\nx\n", b"one output")
        source = pdf.with_suffix(".yu")
        config = pdf.with_suffix(".json")
        config.write_text("{}")
        source.write_text("my d = '{office  \r\nABC}", newline="")
        items = render(binary, latin, config, source, pdf, b"13\noffice  \r\nABC\n")
        text = source.read_bytes()
        assert [text[i["source"]["start"]:i["source"]["end"]] for i in items] == [
            b"o", b"ffi", b"c", b"e", b"A", b"B", b"C"
        ]
        print(f"{len(entries)} Japanese placements, one ligature, hidden spaces, CRLF and mismatches passed.")


if __name__ == "__main__":
    main(*sys.argv[1:])
