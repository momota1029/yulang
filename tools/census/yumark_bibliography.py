"""Check the article template against its linked HTML, PDF and source map."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET

from pypdf import PdfReader


def check(binary, math, mincho, gothic, directory):
    examples = Path(__file__).resolve().parents[2] / "notes/verification"
    header = """use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::theorem::*
use std::mark::table::*
use std::mark::bibliography::*

output manuscript::get()

...

"""
    sample = (examples / "yumark-bibliography.yum").read_text()
    source = directory / "article.yu"
    page = directory / "article.html"
    pdf = directory / "article.pdf"

    def render(body, print_copy=False, error=None):
        source.write_text(header + body)
        output = pdf if print_copy else page
        previous = output.read_bytes() if error else None
        args = (["--map", "--flow", source, pdf, "𝑥𝑦𝑎𝑏𝑐𝑛+−=0123456789√()", math, mincho,
                 "--body", gothic] if print_copy else ["--html", source, page])
        result = subprocess.run([binary, *args], capture_output=True, text=True, timeout=45)
        if error:
            assert result.returncode and error in result.stderr, result.stderr
            assert previous == output.read_bytes()
            return result.stderr
        assert not result.returncode, result.stderr
        return json.loads(result.stdout)["entries"] if print_copy else page.read_text()

    html = render(sample)
    links = re.findall(r"<a href='#([^']+)'[^>]*>([^<]+)</a>", html)
    targets = dict(re.findall(r"<strong id='([^']+)'[^>]*>([^<]+)</strong>", html))
    citations = [(k, v) for k, v in links if v.startswith("[")]
    assert [v for k, v in citations] == ["[1]", "[2]", "[1]"]
    assert citations[0] == citations[2]
    assert all(targets[k] == v for k, v in citations)
    assert all(f"id='{k}'" in html for k, _ in links)
    assert len({k for k, v in links if v in ("[1]", "[2]", "図1.1.1", "定理2.1.1")}) == 4
    assert "立方数" not in html
    assert html.index("タイルの並べ方") < html.index("平方の差」")

    entries = render(sample, print_copy=True)
    raw = source.read_bytes()
    sites = {raw[s["start"]:s["end"]] for s in (e["source"] for e in entries)}
    assert {b'\\bib("tiles")', b'\\bib("sum")', b'\\books()'} <= sites
    trace = ET.fromstring(subprocess.check_output(["mutool", "draw", "-q", "-F", "trace", pdf]))
    text = "".join("".join(g.get("unicode") for g in trace.findall(".//g")).split())
    assert "[1]教材班「タイルの並べ方」" in text and "[2]教材班「平方の差」" in text
    assert "立方数" not in text
    for label in ("定理2.1.1", "図1.1.1", "表2.2.1", "(2.1.1)"):
        assert text.count(label) == 2, label

    def destinations(p):
        for annot in p["/Annots"]:
            dest = annot.get_object()["/Dest"]
            yield (dest[0].idnum, *dest[2:])

    first, second = PdfReader(pdf).pages
    cite1, figure, theorem = list(destinations(first))[-3:]
    cite2, equation, repeated, table = destinations(second)
    assert cite1 == repeated and cite1[0] == second.indirect_reference.idnum
    assert len({cite1, cite2, figure, theorem, equation, table}) == 6

    # Inserting two sections updates the forward reference as well as both counters.
    moved = render(sample.replace(r'##:difference', r'''##:before 準備

前。

##:next 準備二

次。

##:difference'''))
    assert moved.count("定理2.3.1") == moved.count("(2.3.1)") == 2
    assert "定理2.1.1" not in moved and "(2.1.1)" not in moved

    scopes = render(r'''\chapter("start","最初")

\theorem{ひとつ。}

\theorem{ふたつ。}

\subsection("here","節")

\theorem{節のひとつ。}

\chapter("after","次章")

\theorem{次章のひとつ。}''')
    assert re.findall(r"定理[0-9.]+", scopes) == ["定理1.1", "定理1.2", "定理1.1.1", "定理2.1"]

    sections = render(r"""\subsection("first","最初")

\theorem{最初。}

$$x \label("first-eq")$$

\subsection("second","次の節")

\theorem{次。}

$$x \label("second-eq")$$""")
    assert re.findall(r"定理[0-9.]+", sections) == ["定理1.1", "定理2.1"]
    assert "(1.1)" in sections and "(2.1)" in sections

    # The template supplies both the printed entry and ordinal. The list may come first.
    custom = r'''\my b = work "x" "青山" "A & B" "年報" 2025;
\my mark (x:int) = "〈" + x.show + "〉";
\my short (p:publication) = p.title + " " + p.year.show;
\my sources () = bibliography_with mark short [b];

\sources()

\theorem(ref="x"){本文。}

まず\bib("x")、次に\theorem_ref("x")。'''
    styled = render(custom)
    assert styled.count("〈1〉") == 2 and "A &amp; B 2025" in styled and "青山" not in styled
    assert styled.count("定理1") == 2
    render(custom.replace("short [b]", "short [b,b]"), error=r'duplicate bibliography key \"x\" at entry 1 at source')
    message = render(r'欠落\bib("missing")。', print_copy=True, error=r'unknown bibliography key \"missing\" at source')
    start = source.read_bytes().index(b"missing")
    assert f"{source}:{start}..{start + len(b'missing')}:" in message, message
    # A key in one namespace never supplies a missing target in the other.
    render(custom.replace(r'\theorem(ref="x"){本文。}', ""), error=r'unknown label \"x\"')
    render(r'\theorem(ref="x"){本文。}' + "\n\n" + r'文献\bib("x")。',
           error=r'unknown bibliography key \"x\"')
    print("Bibliography order, scoped counters, source map, HTML and PDF targets OK")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(*sys.argv[1:], Path(folder))
