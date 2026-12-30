"""End-to-end Beamer import with actual row heights, size switches and provenance."""
import argparse
import json
from pathlib import Path
import os
import re
import subprocess
import tempfile
from zipfile import ZipFile
from xml.etree.ElementTree import fromstring

from yumark_beamer import migrate, split_point


def check_wrapper_boundary():
    # Blank lines after a displayed formula must not carry a finished
    # size change over to the continuation, or add a second closing brace.
    first = b"\\fit(9){\n\n$$ x $$\n\n\n}"
    second = b"\\fit(8){\n\nAfter.\n}"
    body = first + b"\n\n" + second
    pos, insertion = split_point(body, 0, len(body), [])
    assert pos == len(first) and insertion == "\n\n}\n\n\\slide[続き]{\n\n".encode()
    inside = b"\\fit(9){\n\nBefore\n\nAfter\n}"
    _, insertion = split_point(inside, 0, len(inside), [])
    assert insertion.startswith(b"\n}\n\n}") and insertion.endswith(b"\\fit(9){\n\n")



def check(canvas, yulang, fonts):
    tex = (r"""\documentclass[aspectratio=169,11pt]{beamer}
\begin{document}
\begin{frame}{A}
\small Alpha $x$.
\end{frame}
\begin{frame}{B}
\scriptsize
""" + "\n\n".join(rf"Row {i} and $x$." for i in range(36)) + r"""
\end{frame}
\begin{frame}{C}
A short conclusion.
\end{frame}
\end{document}
""")
    source, output = Path("talk.tex"), Path("talk.yu")
    source.write_bytes(tex.encode())
    m = migrate(canvas, fonts, source, output)
    assert source.read_bytes() == tex.encode()
    assert json.loads(Path("talk.yu.map.json").read_bytes()) == m
    assert m["draft"]["review"] == "pending"
    data = output.read_bytes()
    frames = [r for r in m["items"] if r["kind"] == "frame"]
    assert len(frames) == 3
    assert ["frame split (height)" in r.get("review", []) for r in frames] == [False, True, False]
    assert data[frames[1]["yu_start"]:frames[1]["yu_end"]].count(b"\\slide[") == 2
    # The paragraph after the split still has the frame's scriptsize.
    halves = data[frames[1]["yu_start"]:frames[1]["yu_end"]].split("\\slide[続き]{".encode())
    assert len(halves) == 2
    assert all(half.count(b"\\fit(8){") >= 1 for half in halves)
    assert len(m["math"]["formulas"]) == 37
    for f in m["math"]["formulas"]:
        assert data[f["yu_start"]:f["yu_end"]] == b"$ x $"
    try:
        migrate(canvas, fonts, source, output)
    except FileExistsError:
        pass
    else:
        raise AssertionError("must not replace existing draft")
    assert data == output.read_bytes()
    for suffix in ("pptx", "pdf", "tex"):
        subprocess.run([yulang, output, "-o", "out."+suffix], check=True)
    assert Path("out.pdf").read_bytes().startswith(b"%PDF-")
    exported = Path("out.tex").read_text()
    assert "paperwidth=160mm,paperheight=90mm" in exported
    assert "\\fontsize{8bp}" in exported and "\\fontsize{10bp}" in exported
    with ZipFile("out.pptx") as archive:
        size = fromstring(archive.read("ppt/presentation.xml")).find("{*}sldSz")
        assert (size.get("cx"), size.get("cy")) == ("5760000", "3240000")
        slides = [f for f in archive.namelist() if re.fullmatch(r"ppt/slides/slide\d+\.xml", f)]
        assert len(slides) == 4
        content = b"".join(archive.read(f) for f in slides)
        assert all(f'sz="{pt}00"'.encode() in content for pt in (8, 10, 11, 14))


def check_width(canvas, fonts):
    # The multi-byte prefix and following formula exercise both byte ranges.
    formula = "\\[\n" + " ".join(["x"] * 92) + "\n\\]"
    tex = (r"""\documentclass[aspectratio=169,11pt]{beamer}
\begin{document}
\begin{frame}{Width}
あ $x$.
""" + formula + r"""
After $y$.
\end{frame}
\end{document}
""")
    source, output = Path("wide.tex"), Path("wide.yu")
    source.write_bytes(tex.encode())
    m = migrate(canvas, fonts, source, output)
    before, wide, after = m["math"]["formulas"]
    assert wide["reason"] == "formula exceeds Beamer width"
    assert tex.encode()[wide["start"]:wide["end"]] == formula.encode()
    data = output.read_bytes()
    assert data[wide["yu_start"]:wide["yu_end"]].startswith(b'\\literal("')
    assert b"\\tex_literal(" not in data
    assert data.count(b"\\slide[") == 1
    for row, body in [(before, b"$ x $"), (after, b"$ y $")]:
        assert "reason" not in row
        assert data[row["yu_start"]:row["yu_end"]] == body


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("canvas", type=Path)
    parser.add_argument("yulang", type=Path)
    args = parser.parse_args()
    canvas, yulang = args.canvas.resolve(), args.yulang.resolve()
    fonts = Path(os.environ["YUMARK_FONTS"]).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        os.chdir(tmp)
        check_wrapper_boundary()
        check(canvas, yulang, fonts)
        check_width(canvas, fonts)
