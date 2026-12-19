"""Check the package manuscript in print and HTML, including failed revisions."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from pypdf import PdfReader
from yumark_article_chapters import BOOK, editor, fonts


def check(binary, folder):
    for path in (BOOK.parent / "yumark_packages").glob("*.yu"):
        shutil.copy(path, folder)
    main, child = folder / "main.yu", folder / "method.yu"
    pdf, html = folder / "paper.pdf", folder / "paper.html"
    source = child.read_text()
    mapping = json.loads(subprocess.check_output([binary, "--map", "--flow", main, pdf, *fonts()]))
    files = {path: path.read_bytes() for path in (main, child)}
    sites = set()
    for entry in mapping["entries"]:
        file = Path(entry.get("file", mapping["file"]))
        start, end = (entry["source"][key] for key in ("start", "end"))
        assert 0 <= start < end <= len(files[file])
        raw = files[file][start:end].decode()
        if entry["kind"] == "embedding":
            sites.add((file, raw))
    for name in ("walk", "direct", "routes", "values", "legs"):
        assert (main, rf"\method::{name};") in sites
    for line in source.splitlines():
        if line.startswith((r"\figure:", r"\table:")):
            assert (child, line) in sites
    for command in (r"\horizontal;", r"\vertical;", r"\paths()", r"\lengths()", r"\equation_ref(direct)"):
        assert (child, command) in sites

    pages = PdfReader(pdf).pages
    assert len(pages) == 2
    links = [tuple(a.get_object()["/Dest"]) for p in pages for a in p["/Annots"]]
    walk, direct, routes, values, top, bottom, eq, again, legs, gap, table = links
    # Parent and first row share a position in print but have distinct HTML IDs.
    assert walk == again and direct == eq and values == table and legs == top != bottom
    assert len(set(links)) == 7
    assert routes[0] == values[0] == gap[0] == pages[1].indirect_reference
    assert walk[0] == top[0] == bottom[0] == pages[0].indirect_reference

    with editor(binary, ["--html", main, html]) as build:
        first = build()
        assert first["ok"], first
        original = html.read_text()
        anchors = re.findall(r" id='(.*?)'", original)
        refs = re.findall(r"<a href='#(.*?)' [^>]*>(.*?)</a>", original)
        assert [text for _, text in refs] == [
            "式(2.2)", "式(2.3)", "図2.1", "表2.1", "式(2.1a)", "式(2.1b)",
            "(2.3)", "式(2.2)", "式(2.1)", "式(3.1)", "表2.1"]
        ids = [name for name, _ in refs]
        assert all(anchors.count(name) == 1 for name in ids)
        assert len(set(ids)) == 8
        assert ids[0] == ids[7] and ids[1] == ids[6] and ids[3] == ids[10]
        assert original.count("<mover accent='false'>") == 2
        assert "方眼に沿う七歩と両端を結ぶ線分" in original
        assert "移動方向ごとの歩数と二つの距離" in original

        def reject(before, after, diagnostic):
            assert before in source
            child.write_text(source.replace(before, after))
            result = build()
            assert not result["ok"] and diagnostic in result["error"], result
            assert html.read_text() == original

        reject("equation_ref(direct)", "equation_ref(routes)", "belongs to figure, expected equation")
        reject("routes[", "renamed[", 'Unknown("routes")')
        reject("$$::legs", "$$::other", 'Unknown("legs")')
        reject(r"\label:horizontal", r"\label:other", 'Unknown("horizontal")')
        child.write_text(source)
        assert build()["ok"] and html.read_text() == original

        # The title is an inline document. A link in it keeps its own byte
        # range in the child, separate from the whole figure and its body.
        rich = source.replace("方眼に沿う七歩と両端を結ぶ線分", r"\walk;の $a$ と $b$")
        child.write_text(rich)
        assert build()["ok"]
        # Only the figure has a stroke on the outer SVG. Both the prose
        # before it and the caption can now contain formula SVGs.
        [caption] = re.findall(r"<svg [^>]*stroke='currentColor'[^>]*>.*?</svg>(.*?)</p>",
                               html.read_text(), re.S)
        start = rich.encode().index(b"[\\walk;") + 1
        assert f"data-source='{start}:{start + 6}' data-file='method.yu'" in caption
        assert "式(2.2)</a>" in caption and caption.count("<math ") == 2
        assert caption.count("<span data-formula") == 2
    print("Equation groups and rows, captions, links, source positions and recovery OK")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        check(Path(sys.argv[1]), Path(temp))
