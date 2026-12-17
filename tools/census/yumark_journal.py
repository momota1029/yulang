"""Check a two-column manuscript with STIX Two Math and IPAex Mincho/Gothic."""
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
    header, marker, _ = (examples / "yumark-math-script.yu").read_text().partition("\n...\n")
    article = (examples / "yumark-journal.yum").read_text()
    src = directory / "paper.yu"
    pdf = directory / "paper.pdf"
    html = directory / "paper.html"
    slots = "𝑎𝑏𝑐𝑑𝑒𝑓𝑔ℎ𝑖𝑗𝑘𝑙𝑚𝑛𝑜𝑝𝑞𝑟𝑠𝑡𝑢𝑣𝑤𝑥𝑦𝑧+−=0123456789√()×,⋅≤≥→∑∫"

    def render(body, web=False, error=None):
        src.write_text(header + marker + body)
        args = (["--html", src, html] if web else
                ["--map", "--flow", src, pdf, slots, math, mincho, "--body", gothic])
        previous = (html if web else pdf).read_bytes() if error else None
        r = subprocess.run([binary, *args], capture_output=True, text=True, timeout=60)
        if error:
            assert r.returncode and error in r.stderr, r.stderr
            assert previous == (html if web else pdf).read_bytes()
            return
        assert not r.returncode, r.stderr
        return html.read_text() if web else json.loads(r.stdout)["entries"]

    entries = render(article)
    raw = src.read_bytes()
    sites = {}
    for entry in entries:
        span = entry["source"]
        key = raw[span["start"]:span["end"]].decode()
        sites.setdefault(key, []).append(entry["placement"])
    left = sites["#:tiles 正方形を一回り広げる"][0]
    right = sites["#:bounds 平方根を挟む"][0]
    assert left["left"] == 54 and abs(right["left"] - 308.64) < .01
    assert abs(left["top"] - right["top"]) < .01
    assert sites[r"\ref:bounds;"][0]["top"] < left["top"]
    assert sites["[等式]:eq[step]"][0]["left"] >= right["left"] - .01
    page, = PdfReader(pdf).pages
    links = [a.get_object() for a in page["/Annots"]]
    forward, first, second, equation, note = links
    assert first["/Dest"] == second["/Dest"]
    assert first["/Rect"][2] - first["/Rect"][0] > 32
    assert forward["/Dest"][2] > 300 and equation["/Dest"][2] > 300
    assert note["/Rect"][0] > 300 and note["/Dest"][2] > 300 and note["/Dest"][3] < 80
    web = render(article, True)
    for text in ("第3節", "式(1.1)", "等式(1.1)", "式(3.1)"):
        assert ">" + text + "</a>" in web
    assert all(f"id='{k}'" in web for k in re.findall("href='#([^']+)'", web))

    formulas = r'''手前の\ref:step;と[式]:eq[step]と[式]:eq_name("step")。

$$a &= x_1^2 \label("step") \ b &= x^2_1$$
'''
    assert render(formulas, True).count(">式(1)</a>") == 3
    render(formulas)
    trace = ET.fromstring(subprocess.check_output(["mutool", "draw", "-q", "-F", "trace", pdf]))
    xy = [(g.get("unicode"), float(g.get("x")), float(g.get("y"))) for g in trace.findall(".//g")]
    starts = [i for i, (c, _, _) in enumerate(xy) if c == "="]
    a, b = starts
    # Both input orders produce the same simultaneous scripts, and both
    # relations share a horizontal position even with a tag on only one row.
    for i in range(4):
        c, x, y = xy[a+i]
        d, u, v = xy[b+i]
        assert c == d and abs(x-u) < .002 and abs(v-y-19) < .002
    assert xy[a+2][2] < xy[a][2] < xy[a+3][2]
    render(r'[式]:eq[missing]', True, "unknown label")
    render(r'[式]:eq[$x$]', True, "RenderInline")
    render(r'\two_columns(22,20)' + "\n\n$$" + "x " * 45 + "$$", error="TooWide")
    print("Journal columns, note, destinations, source spans, scripts and diagnostics OK")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(*sys.argv[1:], Path(tmp))
