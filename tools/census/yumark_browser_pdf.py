"""Compare browser downloads with the corresponding native PDF bytes."""
from pathlib import Path
import subprocess
import sys
import tempfile

from yumark_article_chapters import BOOK, fonts


def check(binary, preview, work):
    root = BOOK.parents[1]
    subprocess.run(["node", root / "web/playground/scripts/check-preview-pdf.mjs",
                    preview, work], check=True, timeout=120)
    for book in ["article", "sources"]:
        main = BOOK.parent / ("yumark_" + book) / "main.yu"
        reference = work / "native.pdf"
        subprocess.run([binary, "--flow", main, reference, *fonts()], check=True, timeout=60)
        downloaded = (work / (book + ".pdf")).read_bytes()
        assert downloaded.startswith(b"%PDF") and downloaded == reference.read_bytes(), book
    # With no virtual.bib in the source set, these two works were
    # supplied entirely by a Yulang resource handler.
    from pypdf import PdfReader
    content = "".join(page.extract_text() for page in PdfReader(work / "handler.pdf").pages)
    assert "[1]規則[2]検算" in "".join(content.split()), content
    edited = (work / "edited.pdf").read_bytes()
    assert edited != downloaded and edited == (work / "restored.pdf").read_bytes()
    print("Native and browser PDFs match, including all pages, links and text")


if __name__ == "__main__":
    # Sandboxed Chromium needs a shared download path.
    with tempfile.TemporaryDirectory(dir=Path.home()) as directory:
        check(sys.argv[1], sys.argv[2], Path(directory))
