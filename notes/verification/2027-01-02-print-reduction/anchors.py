"""Check the positions around scripts against upLaTeX using the existing PDF reader."""
import os
from pathlib import Path
import runpy
import sys
import unicodedata
import xml.etree.ElementTree as ET

d = Path(sys.argv[1]).resolve()
os.environ.update(YUAMI_CACHE="off", YUMARK_FONTS=str(d / "complete"), SOURCE_DATE_EPOCH="1800000000")
for key in ("YULANG_CACHE", "YUMARK_BODY_FONTS", "YUAMI_STANDARD_HEADERS"):
    os.environ.pop(key, None)
checks = runpy.run_path("tools/check-yumark-jsarticle.py")
yu = checks["PTEX_YU"].replace("@", "11") + r"""
Start

$$ "甲" x_i "乙" y^2 "丙" x_i^2 "丁" $$
"""
tex = checks["PTEX_TEX"].replace("@", "11") + r"""
Start
\[\text{甲}x_i\text{乙}y^2\text{丙}x_i^2\text{丁}\]
\end{document}
"""
letters = "甲xi乙y2丙x2i丁"


def positions(work, name):
    data = checks["run"](work, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name)
    found = [(c, float(ch.get("x")), float(ch.get("y")))
             for ch in ET.fromstring(data).iter("char")
             if (c := unicodedata.normalize("NFKC", ch.get("c"))) in letters]
    assert "".join(c for c, _, _ in found) == letters
    return found


def compare(version):
    work = d / ("positions-" + version)
    work.mkdir(exist_ok=True)
    tool = d / version
    os.environ["YUMARK_FONTS"] = str(d / "complete")
    checks["compare_math_anchors"](work, tool, yu, tex, list(letters), .06)
    os.environ["YUMARK_FONTS"] = str(d / "fonts")
    checks["run"](work, tool, "article.yu", "-o", "compact.pdf")
    result = [positions(work, name) for name in ("original.pdf", "native.pdf", "compact.pdf")]
    os.environ["YUMARK_FONTS"] = str(d / "complete")
    return result


baseline = None
print("version", "glyph", "tex_x", "tex_y", "full_x", "full_y", "basic_x", "basic_y", sep="\t")
for version in sys.argv[2:]:
    result = compare(version)
    if baseline is None:
        baseline = result
    assert baseline == result
    for (c, x, y), (_, a, b), (_, u, v) in zip(*result, strict=True):
        print(version, c, x, y, a, b, u, v, sep="\t")
    sys.stdout.flush()
    work = d / ("anchors-" + version)
    work.mkdir(exist_ok=True)
    for name in ("check_js_script_text", "check_ptex_mixed", "check_word_space_and_parenthesis_scripts"):
        checks[name](work, d / version)
        print(version, name, file=sys.stderr, flush=True)
