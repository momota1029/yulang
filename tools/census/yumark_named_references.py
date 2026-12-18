"""Check named values through the article renderer and both link backends."""
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from pypdf import PdfReader
from yumark_article_chapters import BOOK, editor, fonts


def check(binary, folder):
    for path in (BOOK.parent / "yumark_references").glob("*.yu"):
        shutil.copy(path, folder)
    main, child = folder / "main.yu", folder / "method.yu"
    pdf, html = folder / "article.pdf", folder / "article.html"
    sample, chapter = main.read_text(), child.read_text()
    subprocess.run([binary, "--map", "--flow", main, pdf, *fonts()],
                   check=True, stdout=subprocess.DEVNULL)
    [page] = PdfReader(pdf).pages
    text = "".join(page.extract_text().split())
    assert "定理2.1は1ページにある。" in text, text
    # Two uses of the theorem and three of the lemma share destinations.
    # The deferred string is plain text and adds no link.
    destinations = [tuple(a.get_object()["/Dest"][1:]) for a in page["/Annots"]]
    a, b, c, d, e, f, g = destinations
    assert a == g and c == d == e and len(set(destinations)) == 4

    with editor(binary, ["--html", main, html]) as build:
        first = build()
        assert first["ok"], first
        original = html.read_text()
        targets = dict(re.findall(r"<strong id='(.*?)' [^>]*>(.*?)</strong>", original))
        links = re.findall(r"<a href='#(.*?)' [^>]*>(.*?)</a>", original)
        assert [title for _, title in links] == [
            "定理2.1", "第1節", "補題1.1", "補題1.1", "補題1.1", "観察2.2", "定理2.1"]
        for target, title in links:
            assert targets[target] == ("1　偶数の形" if title == "第1節" else title)
        assert "ページにある" not in original

        def reject(src, message):
            main.write_text(src)
            out = build()
            assert not out["ok"] and message in out["error"], out
            assert html.read_text() == original

        # Dropping a quotation never posts. Copying the resulting fragment
        # duplicates the actual mark even though its declaration is unique.
        drop = 'my drop (d:_ -> [typography,label] _) = fragment \'{省略}\n'
        reject(sample.replace("my observation", drop + "my observation").replace(r"\observation:", r"\drop:"), 'unknown label "remainder"')
        reject(sample.replace(r"\embed mod method", "\\embed mod method\n\\embed method"),
               'duplicate label "preparation"')
        child.write_text(chapter.replace("double", "twice"))
        reject(sample, "double")
        child.write_text(chapter)
        assert build()["ok"] and html.read_text() == original
    print("Named theorem, custom environment, chapter paths, links and recovery OK")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        check(Path(sys.argv[1]), Path(temp))
