"""Exercise the same catalogue through files, author formatting and manuscript edits."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from yumark_article_chapters import BOOK, check_links, editor, fonts

EXAMPLE = BOOK.parent / "yumark_sources"


def documents(binary, folder):
    source = folder / "main.yu"
    html = folder / "paper.html"

    def render(text):
        source.write_text(text)
        subprocess.run([binary, "--html", source, html], check=True, timeout=45)
        return "".join(re.sub("<[^>]*>", "", html.read_text()).split())

    original = (EXAMPLE / "main.yu").read_text()
    printed = render(original)
    assert printed.index("[1]Yulang「固定行の改ページ」") < printed.index("[2]Yulang「固定行の改ページと最適性」")
    assert render(original.replace("refs.bib", "refs.toml")) == printed

    # The same keys in different file formats, with an empty year and a missing one.
    (folder / "data.bib").write_text(r'''@string{j = "数理"}
@article{check, author={青山 and 佐藤}, title={{VM} & 組版}, year={}, journal=j # "年報",
    volume=8, number=3, pages={11--16}, doi="10.1/abc"}
@misc{rules, title={規則}}''')
    (folder / "data.toml").write_text('''[rules]
title = "規則"
[check]
kind = "article"
authors = ["青山", "佐藤"]
title = "VM & 組版"
year = ""
journal = "数理年報"
volume = 8
number = "3"
pages = "11--16"
doi = "10.1/abc"
''')
    style = r'''my short {authors,kind,title = "無題",year = "年不詳",doi = "なし"} =
    kind + "/" + (authors.join "・") + "/" + title + "/" + year + "/" + doi
my articles = references short "data.bib"'''
    custom = original.replace("write_article", style + "\nwrite_article").replace('"refs.bib"', 'articles')
    short = render(custom)
    assert "[1]misc//規則/年不詳/なし" in short
    assert "[2]article/青山・佐藤/VM&amp;組版//10.1/abc" in short
    assert short == render(custom.replace("data.bib", "data.toml"))
    long = render(original.replace("refs.bib", "data.bib"))
    assert "数理年報8(3)pp.11–16doi:10.1/abc" in long
    assert long == render(original.replace("refs.bib", "data.toml"))

    # Check every column at the public formatter, including a present empty
    # final field. A missing field must still select its own default.
    (folder / "fields.bib").write_text(r'''@misc{rules, author={青山 and 佐藤},
        title={T}, year=2026, journal={J}, booktitle={B}, volume=2, number=3,
        pages={11--16}, publisher={P}, doi={10.1/abc}, url={https://example.org},
        edition={E}, note={N}}
@misc{check, title={}, pages={}, note={}}''')
    (folder / "fields.toml").write_text('''[rules]
authors = ["青山", "佐藤"]
title = "T"
year = 2026
journal = "J"
booktitle = "B"
volume = 2
number = 3
pages = "11--16"
publisher = "P"
doi = "10.1/abc"
url = "https://example.org"
edition = "E"
note = "N"
[check]
title = ""
pages = ""
note = ""
''')
    columns = r'''my fields {
    key, kind, authors, title = "t", year = "y", journal = "j", booktitle = "b", volume = "v", number = "n",
    pages = "p", publisher = "pub", doi = "doi", url = "url", edition = "e", note = "note"
} = [key,kind,authors.join("・"),title,year,journal,booktitle,volume,number,
     pages,publisher,doi,url,edition,note].join "|"
my articles = references fields "fields.bib"'''
    filled = custom.replace(style, columns)
    # biblatex interprets the TeX en dash while TOML preserves the literal
    # hyphens. This formatter exposes raw fields. The standard one above
    # explicitly normalizes both page ranges.
    for ext, pages in [("bib", "11–16"), ("toml", "11--16")]:
        text = render(filled.replace("fields.bib", "fields." + ext))
        assert text.endswith(
            f"[1]rules|misc|青山・佐藤|T|2026|J|B|2|3|{pages}|P|10.1/abc|https://example.org|E|N"
            "[2]check|misc|||y|j|b|v|n||pub|doi|url|e|"
        ), text[-230:]

    (folder / "refs.txt").write_text("check:検算|rules:先に引用")
    # Exercise the published snippets in the original document. The
    # heading named works also declares a value with that spelling.
    guide = (EXAMPLE / "README.md").read_text()
    snippets = re.findall(r"```yu\n(.*?)\n```", guide, re.S)
    format_books = next(s for s in snippets if 'references short "refs.bib"' in s)
    read_books = next(s for s in snippets if 'read_entries "refs.txt"' in s)
    provide_books = next(s for s in snippets if 'virtual.bib' in s)
    assert "[1]Yulang「固定行の改ページ」2026" in render(custom.replace(style, format_books))
    assert "[1]先に引用[2]検算" in render(custom.replace(style, read_books))
    assert not (folder / "virtual.bib").exists()
    assert "[1]規則[2]検算" in render(custom.replace(style, provide_books))


def edits(binary, folder):
    # Keep the original five-file performance fixture intact.
    for path in BOOK.glob("*.yu"):
        shutil.copyfile(path, folder / path.name)
    chapter = folder / "conclusion.yu"
    tail = chapter.read_text().split("my books()", 1)[1]
    chapter.write_text("my books()" + tail.replace("[check,rules]", '"refs.bib"'))
    main = folder / "main.yu"
    data = folder / "refs.bib"
    pdf, html = folder / "paper.pdf", folder / "paper.html"
    flow = ["--map", "--flow", main, pdf, *fonts()]
    with editor(binary, flow) as paper, editor(binary, ["--html", main, html]) as page:
        original = data.read_text()
        outputs = []
        for text in (original, original.replace("検証記録", "再検証記録")):
            data.write_text(text)
            result, web = paper(), page()
            assert result["ok"] and web["ok"], (result.get("error"), web.get("error"))
            check_links(html.read_text(), pdf, result["map"], 2, False)
            outputs.append((pdf.read_bytes(), html.read_bytes()))
        assert all(a != b for a, b in zip(*outputs, strict=True))
        assert "再検証記録" in html.read_text()
        fresh = folder / "fresh.pdf"
        mapping = subprocess.check_output([binary, *flow[:3], fresh, *flow[4:]], timeout=60)
        assert json.loads(mapping) == result["map"]
        assert pdf.read_bytes() == fresh.read_bytes()
        for bad, clue in [(None, "refs.bib"), ("@book{missing,", "refs.bib"),
                          (original + original, "refs.bib"),
                          (original.replace("rules,", "missing,"), "rules")]:
            if bad is None:
                data.unlink()
            else:
                data.write_text(bad)
            for build, path, before in zip((paper, page), (pdf, html), outputs[1], strict=True):
                result = build()
                assert not result["ok"] and clue in result["error"], result
                assert path.read_bytes() == before
        data.write_text(original)
        assert paper()["ok"] and page()["ok"]
        assert outputs[0] == (pdf.read_bytes(), html.read_bytes())


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for name in ("refs.bib", "refs.toml"):
            shutil.copyfile(EXAMPLE / name, work / name)
        documents(sys.argv[1], work)
        edits(sys.argv[1], work)
        print("BibTeX, TOML, custom reader and formatter, linked PDF/HTML edits and recovery OK")
