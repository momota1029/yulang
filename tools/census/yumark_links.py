"""Compare HTML destinations and PDF positions with the original Yumark bytes."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from yumark_preview import bundle


def check(binary, math, mincho, gothic, root):
    examples = Path(__file__).resolve().parents[2] / "notes/verification"
    header, marker, _ = (examples / "yumark-math-script.yu").read_text().partition("\n...\n")
    source, html = root / "paper.yu", root / "paper.html"
    pdf, mapping = root / "paper.pdf", root / "paper.json"
    fonts = ["𝑥𝑦𝑎𝑏𝑐+−=0123456789√()", math, mincho, "--body", gothic]

    def write(body):
        source.write_bytes((header + marker + body).encode())

    def render():
        result = subprocess.run([binary, "--map", "--flow", source, pdf, *fonts],
                                check=True, stdout=subprocess.PIPE)
        mapping.write_bytes(result.stdout)
        data = json.loads(result.stdout)
        assert Path(data["file"]) == source
        raw = source.read_bytes()
        hits = {}
        for item in data["entries"]:
            span = item["source"]
            a, b, p = span["start"], span["end"], item["placement"]
            assert 0 <= a < b <= len(raw)
            assert p["left"] < p["right"] and p["top"] < p["bottom"]
            hits.setdefault(raw[a:b].decode(), []).append((a, p["left"], p["top"]))
        return hits

    def web(error=None):
        previous = html.read_bytes() if html.exists() else None
        result = subprocess.run([binary, "--html", source, html], stderr=subprocess.PIPE, text=True)
        if error:
            assert result.returncode and error in result.stderr, result.stderr
            assert html.read_bytes() == previous
        else:
            assert not result.returncode, result.stderr
            return html.read_text()

    write((examples / "yumark-references.yum").read_text())
    hits = render()
    assert len(hits[r'$$a^2 + b^2 = c^2 \label("sum")$$']) == 2  # formula and tag
    assert len({a for a, _, _ in hits[r'\eqref("sum")']}) == 2
    original = pdf.read_bytes()
    subprocess.run([binary, "--flow", source, pdf, *fonts], check=True)
    assert pdf.read_bytes() == original
    page = web()
    assert "<msup>" in page and "<mfrac>" in page and "class='lhs'" in page
    anchors = re.findall(r" id='(p\d+)' data-source='(\d+):(\d+)'", page)
    raw = source.read_bytes()
    locations = {key: raw[int(a):int(b)].decode() for key, a, b in anchors}
    assert len(anchors) == len(locations) == 4
    links = re.findall(r"<a href='#(p\d+)'[^>]*>([^<]+)</a>", page)
    assert [text for _, text in links] == ["定理2", "(2)", "補題1", "(1)", "(2)"]
    for (key, _), name in zip(links, ["pyth", "sum", "square", "area", "sum"]):
        assert f'"{name}"' in locations[key]

    write(r"""\my piece = '[猫\$];
\my wrap (d:_ -> [typography] _) = fragment d;

い\wrap(piece)あ\wrap(piece)う。
次の行。

\theorem(ref="x"){正文。}

式$x$を使う。
""".replace("\n", "\r\n"))
    hits = render()
    for char in ("猫", r"\$"):
        first, second = hits[char]
        assert first[0] == second[0] and first[1] != second[1]
    assert len({a for a, _, _ in hits[r"\wrap(piece)"]}) == 2
    assert "次" in hits and "正" in hits and r'\theorem(ref="x"){正文。}' in hits
    preview = root / "preview.html"
    bundle(mapping, pdf, preview)
    assert "data:image/png" in preview.read_text() and "/*DATA*/" not in preview.read_text()

    write("文字<&>。")
    assert "文字&lt;&amp;&gt;。" in web()
    write(r'式\eqref("absent")。')
    web("unknown label")
    write(r'\my bad = math {mathml:"<script>bad</script>",};' + "\n\n" + r'式\bad;。')
    web("unsupported MathML element")
    print("PDF identity, source reuse, CRLF, escaped dollars, preview, HTML destinations and errors OK")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(*sys.argv[1:], Path(folder))
