"""Reserved page numbers, automatic outlines and link targets in a real book."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from pypdf import PdfReader


def check(binary, math, mincho, gothic, root):
    examples = Path(__file__).resolve().parents[2] / "notes/verification"
    header, marker, _ = (examples / "yumark-math-script.yu").read_text().partition("\n...\n")
    source, pdf, html = (root / ("book." + ext) for ext in ("yu", "pdf", "html"))
    fonts = ["𝑥𝑦𝑎𝑏𝑐+−=0123456789√()", math, mincho, "--body", gothic]

    def run(body, error=None):
        source.write_text(header + marker + body)
        old = pdf.read_bytes() if pdf.exists() else None
        result = subprocess.run([binary, "--map", "--flow", source, pdf, *fonts],
                                capture_output=True, text=True)
        if error:
            assert result.returncode and error in result.stderr, result.stderr
            assert pdf.read_bytes() == old
            return result.stderr
        assert not result.returncode, result.stderr
        return json.loads(result.stdout)["entries"], PdfReader(pdf).pages

    def destinations(page):
        return [link.get_object()["/Dest"][0].idnum for link in page["/Annots"]]

    def web():
        subprocess.run([binary, "--html", source, html], check=True)
        text = html.read_text()
        ids = dict(re.findall(r"<strong id='([^']+)'[^>]*>([^<]*)</strong>", text))
        return [ids[key] for key in re.findall(r"<a href='#([^']+)'", text)]

    # Force one heading per page through the ordinary paragraph style.
    prefix = r'''\my gap = para {align:"left",indent:0,before:510};
\my h name title = paragraph (section name title) gap;

参照先は\page_slot("88","last")頁。

'''
    earlier = "".join(f'\\h("s{i}","第{i}節")\n\n' for i in range(2, 9))
    tail = r'\h("last","末尾")'
    before = prefix + earlier + tail
    after = prefix + earlier + r'\h("s9","追加")' + "\n\n" + tail
    first = None
    for body, expected in [(before, 9), (after, 10)]:
        entries, pages = run(body)
        assert len(pages) == expected
        assert destinations(pages[0]) == [pages[-1].indirect_reference.idnum]
        text = "".join(pages[0].extract_text().split())
        assert f"参照先は{expected}頁" in text, text
        placements = [e["placement"] for e in entries if e["placement"]["page"] == 0]
        assert len(placements) == len("参照先は#頁。")
        if first is not None:
            assert placements == first
        first = placements
        assert web() == ["末尾"]

    err = run(after.replace('"88"', '"8"'), "page 10 requires")
    assert "source bytes" in err and "last" in err and "reserved" in err
    plain = subprocess.run([binary, "--flow", source, pdf, *fonts], capture_output=True, text=True)
    assert plain.returncode and plain.stderr == err, plain.stderr
    run(after.replace('"88","last"', '"88","missing"'), "unknown label")
    for middle, titles in [("", ["甲", "乙"]), ('\\h("z","丙")\n\n', ["甲", "丙", "乙"])]:
        body = prefix.split("参照先")[0] + '\\outline("88")\n\n\\h("x","甲")\n\n' + middle + '\\h("y","乙")'
        entries, pages = run(body)
        targets = [p.indirect_reference.idnum for p in list(pages)[1:]]
        assert len(targets) == len(titles)
        assert destinations(pages[0]) == [d for d in targets for _ in range(2)]
        assert web() == titles
        assert all(e["kind"] == "embedding" for e in entries)
        assert "".join(pages[0].extract_text().split()).startswith(
            "".join(f"{name}{i}" for i, name in enumerate(titles, 2)))
    print("Pages 9/10, invariant placements, missing and narrow slots, outline edits and destinations OK")

    sample = (examples / "yumark-chapters.yum").read_text()
    entries, pages = run(sample)
    assert len(pages) == 2
    a, b = ("".join(p.extract_text().split()) for p in pages)
    assert "図1正方形の分割" in a and "ここでは" in a
    assert "図1（1頁）" in b and "表1四つの部分の面積" in b
    assert "02面積を足す" in b and "正方形（大）９１" in b
    assert pages[0].indirect_reference.idnum in destinations(pages[1])
    raw = source.read_bytes()
    note = [e["placement"] for e in entries if raw[e["source"]["start"]:e["source"]["end"]].startswith(b"\\note(")]
    assert len({m["paragraph"] for m in note}) == 2 and {m["page"] for m in note} == {0}
    assert min(m["top"] for m in note) < 300 and max(m["top"] for m in note) > 500
    original = pdf.read_bytes()
    subprocess.run([binary, "--flow", source, pdf, *fonts], check=True)
    assert pdf.read_bytes() == original
    subprocess.run([binary, "--html", source, html], check=True)
    page = html.read_text()
    assert page.count("<line ") == 6 and page.count("<td>") == 12 and "<aside>" in page
    ids = re.findall(r" id='([^']+)'", page)
    assert all(ids.count(key) == 1 for key in re.findall(r"href='#([^']+)'", page))
    run(sample.replace("7000 7000 48", "7000 70000 48"), "NoPagination")
    run(sample.replace("7000 7000 48", "7000 7000 248"), "outside sketch")
    run(sample.replace("bottom_text 9", "bottom_text 510"), "TooWide")
    run(r'\together(section("alone","末尾"))', "NoPagination")
    # A note attached to the final line must follow that line to page two.
    body = "本文。\n\n"*26 + r'最後\bottom_text(9,"[a]","脚注一")と\bottom_text(9,"[b]","脚注二")。'
    entries, pages = run(body)
    assert len(pages) == 2
    assert "脚注" not in pages[0].extract_text()
    assert destinations(pages[1]) == [pages[1].indirect_reference.idnum]*2
    last = pages[1].extract_text()
    assert last.index("最後") < last.index("脚注一") < last.index("脚注二")
    print("Attached note, diagrams, measured cells, page links and invalid dimensions OK")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(*sys.argv[1:], Path(folder))
