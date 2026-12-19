"""Compare browser downloads with the corresponding native PDF bytes."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from yumark_article_chapters import BOOK, fonts


def check(binary, preview, work):
    root = BOOK.parents[1]
    subprocess.run(["node", root / "web/playground/scripts/check-preview-pdf.mjs",
                    preview, work], check=True, timeout=120)

    def compare(name, main):
        reference = work / "native.pdf"
        subprocess.run([binary, "--flow", main, reference, *fonts()], check=True, timeout=60)
        downloaded = (work / (name + ".pdf")).read_bytes()
        assert downloaded.startswith(b"%PDF") and downloaded == reference.read_bytes(), name
        return downloaded

    article = compare("article", BOOK / "main.yu")
    assert compare("article-en", BOOK / "en/main.yu") != article
    sources = BOOK.parent / "yumark_sources"
    original = compare("sources", sources / "main.yu")
    # The saved draft and its restored copy could agree with each other
    # even if both contained the wrong revision. Rebuild independently.
    main = work / "main.yu"
    main.write_text((sources / "main.yu").read_text())
    data = (sources / "refs.bib").read_text()
    updated = data.replace("検証記録", "再検証記録", 1)
    (work / "refs.bib").write_text(updated)
    edited = compare("edited", main)
    assert edited != original and edited == (work / "restored.pdf").read_bytes()

    # Rebuild both revisions from the multi-chapter archive saved in Chromium.
    archive = json.loads((work / "article.yumark.json").read_text())
    files = archive["files"]
    names = {path.name for path in BOOK.glob("*.yu")} | {"refs.bib"}
    assert set(files) == names and files["refs.bib"] == data
    folder = work / "book"
    folder.mkdir()
    for name in names:
        (folder / name).write_text(files[name])
    assert compare("article-bib", folder / "main.yu") == article
    (folder / "refs.bib").write_text(updated)
    revised = compare("article-edited", folder / "main.yu")
    assert revised != article
    # Rename the entry and its literal reference together. The visible
    # text, first-mention order and links must survive the repair.
    (folder / "refs.bib").write_text(updated.replace("misc{check,", "misc{check-new:2026,"))
    assert r'\bib:check;' in files["method.yu"]
    method = files["method.yu"].replace(r'\bib:check;', r'\bib("check-new:2026")')
    (folder / "method.yu").write_text(method)
    assert compare("article-renamed", folder / "main.yu") == revised

    # With no virtual.bib in the source set, these two works were
    # supplied entirely by a Yulang resource handler.
    from pypdf import PdfReader
    content = "".join(page.extract_text() for page in PdfReader(work / "handler.pdf").pages)
    assert "[1]規則[2]検算" in "".join(content.split()), content
    print("Native and browser PDFs match, including all pages, links and text")


if __name__ == "__main__":
    # Sandboxed Chromium needs a shared download path.
    with tempfile.TemporaryDirectory(dir=Path.home()) as directory:
        check(sys.argv[1], sys.argv[2], Path(directory))
