"""Exercise template-supplied page settings in the real PDF and HTML backends."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET

from pypdf import PdfReader


def check(binary, math, mincho, gothic, root):
    examples = Path(__file__).resolve().parents[2] / "notes/verification"
    header, marker, _ = (examples / "yumark-math-script.yu").read_text().partition("\n...\n")
    source, pdf, html = (root / ("book." + ext) for ext in ("yu", "pdf", "html"))
    fonts = ["𝑥𝑦𝑎𝑏𝑐𝑛+−=0123456789√()", math, mincho, "--body", gothic]
    setup = (examples / "yumark-spread-settings.yum").read_text() + "\n"
    sample = (examples / "yumark-bibliography.yum").read_text()

    def run(body, error=None):
        source.write_text(header + marker + body)
        old = pdf.read_bytes() if error else None
        result = subprocess.run([binary, "--map", "--flow", source, pdf, *fonts],
                                capture_output=True, text=True, timeout=45)
        if error:
            assert result.returncode and error in result.stderr, result.stderr
            assert old == pdf.read_bytes()
            return
        assert not result.returncode, result.stderr
        return [x["placement"] for x in json.loads(result.stdout)["entries"]], PdfReader(pdf).pages

    def web():
        subprocess.run([binary, "--html", source, html], check=True, timeout=45)
        return re.sub(r" data-source='[^']+'|[p][0-9]+(?=')", "", html.read_text())

    def text(p):
        return "".join(p.extract_text().split())

    plain, _ = run(sample)
    normal = web()
    moved, pages = run(setup + sample)
    assert web() == normal
    a, b = pages
    assert text(a).startswith("図形から考える奇数") and text(a).endswith("―2―")
    assert text(b).startswith("隣り合う平方数の差2式") and text(b).endswith("―3―")
    assert "図形から考える21.1" in text(a) and "式で確かめる32.1" in text(a)
    for x, y in zip(plain, moved, strict=True):
        for key in ("page", "row", "bytes", "paragraph", "top", "bottom"):
            assert x[key] == y[key], (key, x, y)
        for side in ("left", "right"):
            assert abs(y[side] - x[side] - (-14, 14)[x["page"]]) < 0.001
    for page in pages:
        for annotation in page["/Annots"]:
            dest = annotation.get_object()["/Dest"]
            left = {a.indirect_reference.idnum: 34, b.indirect_reference.idnum: 62}
            assert dest[2] == left[dest[0].idnum]

    trace = ET.fromstring(subprocess.check_output(["mutool", "draw", "-q", "-F", "trace", pdf]))
    # A folio lies at the outer edge. The final dash is one em wide.
    first, second = trace.findall("page")
    assert abs(float(first.findall(".//g")[-5].get("x")) - 34) < 0.01
    assert abs(float(second.findall(".//g")[-1].get("x")) + 11 - (419.53-34)) < 0.01

    gap = r'''\my apart = para {align:"left",indent:0,before:510};
\my next (d:_ -> [typography] _) = paragraph (fragment d) apart;

'''
    body = gap + r'''\chapter("one","第一章")

\subsection("a","前節")

\subsection("b","後節")

参照先は\page_slot("88","last")頁。

\next{続き。}

\my ch name title = paragraph (chapter name title) apart;

\ch("last","第二章")

最後。'''
    book = setup.replace('left: "chapter"', 'left: "section"').replace('first:2', 'first:8')
    _, pages = run(book + body)
    assert list(map(text, pages))[1:] == ["後節続き。―9―", "2第二章最後。―10―"], list(map(text, pages))
    assert text(pages[0]).startswith("前節1第一章") and "参照先は10頁" in text(pages[0])
    hidden = book.replace("first:8", "first:8,hide_head:true,hide_number:true")
    _, pages = run(hidden + body)
    assert text(pages[0]).startswith("1第一章") and text(pages[0]).endswith("10頁。")
    assert text(pages[1]) == "後節続き。―9―"
    run(hidden + body.replace('"88"', '"8"'), "page 10 requires")

    # Notes change the row indices of all later paragraphs.
    _, pages = run(book + r"""\my apart = para {align: "left",indent:0,before:510};
\my h name title = paragraph (subsection name title) apart;

\subsection("one","最初")

本文\bottom_text(9,"*","注釈")。

\h("two","次の節")

次頁。""")
    assert len(pages) == 2 and "注釈" in text(pages[0])
    assert text(pages[1]).startswith("次の節2次の節")
    custom = setup.replace('left: "chapter"', 'left: fixed_head "固定"').replace(
        'position: "outside"', 'position: "none"').replace("419.53", "360").replace(
        "595.28", "480").replace("top:68", "top:50").replace("leading:19", "leading:24")
    places, pages = run(custom + "あ\nい")
    assert list(pages[0].mediabox)[2:] == [360, 480]
    assert text(pages[0]) == "固定あい"
    assert places[0]["top"] == 50 and abs(places[-1]["top"]-74) < .01
    run(custom.replace("固定", "幅"*40) + "あ", "label too wide")
    run(custom.replace("top:50", "top:12") + "あ", "insufficient page margin")
    run(custom.replace("outer:34", "outer:400") + "あ", "Geometry")
    run(setup + "\\setup()\n\n本文。", "multiple paper settings")
    print("Mirrored margins, running heads, hidden folios, shifted references and paper dimensions OK")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(*sys.argv[1:], Path(folder))
