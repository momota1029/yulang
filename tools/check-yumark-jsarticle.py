#!/usr/bin/env python3
"""Check mixed Japanese and English lines against upLaTeX, without a guide.

Needs pLaTeX, upLaTeX, TikZ, dvipdfmx and mutool. The article size comparison
also runs when XeLaTeX and xeCJK are installed. Set YULANG to the binary to
test and YUMARK_FONTS to the directory containing the preview fonts.
Set TEX_SYMBOLS to the companion built with --math to check its PDF glyphs too.
"""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unicodedata
import xml.etree.ElementTree as ET

TEXT = ("例127。ある条件のもとでこの空間のhomeomorphismとdiffeomorphismを"
        "区別できる。以下に具体例を挙げる。")

TEX = r"""\documentclass[uplatex,dvipdfmx,10pt,a4paper]{jsarticle}
\usepackage[left=25mm,right=102mm,top=25mm,bottom=25mm]{geometry}
\setlength{\emergencystretch}{@em}
\begin{document}
BODY
\end{document}
"""

YU = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(margin=25, width=83, emergency_stretch=@, manuscript::get())
...
BODY
"""


HEAD_LIST_TEX = r"""\documentclass[uplatex,dvipdfmx,11pt]{jsarticle}
\usepackage{amsmath,amsthm,enumitem}
\newtheorem{lemma}{Lemma}
\setlist[enumerate]{leftmargin=2em,itemsep=0.25em,topsep=0.4em}
\begin{document}
上の結果を用いる。
\begin{lemma}[最小性と支配]\label{min}
\begin{enumerate}[label=(\alph*)]
\item 可分距離空間の間の写像について，次の関係が成り立つ。このことから両方の下限は達成される。
\item 二番目の場合も同様である。
\end{enumerate}
\end{lemma}
直後の文章と次の補題。
\begin{lemma}
\begin{enumerate}[label=(\alph*)]
\item この場合にも成立する。
\item 証明は同様である。
\end{enumerate}
\noindent 以上が二通りの場合である。
\end{lemma}
\paragraph{結論．}（補足）最後の文章。
\begin{enumerate}
\item 結論の理由。
\end{enumerate}
\paragraph{補足，}特別な場合。
\end{document}
"""

HEAD_LIST_YU = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*
my lemma = newtheorem("Lemma", "lemma", "document")
jsarticle(size=11, manuscript::get())
...

上の結果を用いる。

\lemma(ref="min"):
    \theorem_note[最小性と支配]

    \enumerate(label="(a)", spacing=0.25, margin=2, around=0.4):
        1. 可分距離空間の間の写像について，次の関係が成り立つ。このことから両方の下限は達成される。

        2. 二番目の場合も同様である。

直後の文章と次の補題。

\lemma:
    \enumerate(label="(a)", spacing=0.25, margin=2, around=0.4):
        1. この場合にも成立する。

        2. 証明は同様である。

    \noindent()

    以上が二通りの場合である。

\paragraph_title[結論．]（補足）最後の文章。

\enumerate(spacing=0.25, margin=2, around=0.4):
    1. 結論の理由。

\paragraph_title[補足，]特別な場合。
"""


def run(root, *args):
    p = subprocess.run(args, cwd=root, capture_output=True, timeout=90)
    if p.returncode:
        raise RuntimeError(f"{args} failed\n{(p.stdout + p.stderr)[-1600:].decode(errors='replace')}")
    return p.stdout


def rows(root, pdf):
    text = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
    items = []
    for page, group in enumerate(ET.fromstring(text).iter("page")):
        for ch in group.iter("char"):
            x, y = float(ch.get("x")), float(ch.get("y"))
            glyph = unicodedata.normalize("NFKC", ch.get("c"))
            if not glyph.isspace() and y < 770:
                # A zero-width continuation of fi, fl or ffi belongs
                # to its ligature. PDF rounding can put its nominal x
                # a few thousandths of a point past the next glyph.
                if (glyph in ("f", "i", "l") and items and items[-1][:2] == (page, y)
                        and items[-1][3] == "f"):
                    quad = ch.get("quad", "").split()
                    if len(quad) == 8 and quad[0] == quad[2]:
                        x = items[-1][2]
                items.append((page, y, x, glyph))
    result = []
    # MuPDF can assign the final letter of an expanded ligature the
    # same x as the next glyph. Preserve their order on a coordinate tie.
    for page, y, x, ch in sorted(items, key=lambda item: item[:3]):
        if not result or page != result[-1][0] or y - result[-1][1] > 0.3:
            result.append((page, y, []))
        result[-1][2].append((x, ch))
    return [(page, y, "".join(ch for _, ch in sorted(chars, key=lambda item: item[0])))
            for page, y, chars in result]


def typeset(root, tool, manuscript, original, *, literal_hyphens=False):
    source = root / "article.yu"
    source.write_text(manuscript, encoding="utf8")
    run(root, tool, source.name, "-o", "native.pdf")
    run(root, tool, source.name, "-o", "export.tex")
    exported = (root / "export.tex").read_text(encoding="utf8")
    # Build the comparison document from an independent source. Use a
    # different stem and start each case without a PDF or source map.
    (root / "original.tex").write_text(original, encoding="utf8")
    run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "original.tex")
    run(root, "dvipdfmx", "-q", "original.dvi")
    tex = rows(root, "original.pdf")
    yu = rows(root, "native.pdf")
    if len(tex) != len(yu):
        raise ValueError((tex, yu))
    for (p, y, t), (q, z, s) in zip(tex, yu):
        # The automatic dash is drawn separately in Yumark so that
        # selecting both halves of a word preserves the original spelling.
        expected = t if literal_hyphens else t.removesuffix("-")
        if r"\ja_dash;" in manuscript:
            # dvipdfmx can map the shared Japanese glyph CID 114 back
            # to U+2012. Native output retains the input U+2013.
            expected = expected.replace("‒", "–")
        if p != q or abs(y - z) > 0.12 or expected != s:
            raise ValueError((tex, yu))
    return tex, yu, exported


def compare(root, tool, em):
    tex, yu, exported = typeset(root, tool, YU.replace("@", str(em)).replace("BODY", TEXT),
                               TEX.replace("@", str(em)).replace("BODY", TEXT))
    assignment = r"\setlength{\emergencystretch}{" + str(em) + "em}"
    if assignment not in exported:
        raise ValueError(f"missing {assignment} in {exported}")
    if len(yu) != 3 or "".join(row[2] for row in yu) != TEXT:
        raise ValueError("hyphenation changed the source text")
    return tex[0][2]


def check_chapter_pitch(root, tool):
    # The chapter number is \huge. Every line of the title uses \Huge.
    title = "甲" + "山" * 26 + "乙"
    for starred in (False, True):
        command = r"\chapter*" if starred else r"\chapter"
        heading = (r"\chapter_title[" + title + "]" if starred else
                   '\\division("chapter"):\n    # ' + title)
        tex = (r"""\documentclass[uplatex,dvipdfmx,11pt,a4paper,papersize]{jsbook}
\begin{document}
""" + command + "{" + title + "}\n丙。\n\\end{document}\n")
        yu = (YU.split("jsarticle(")[0] + "jsbook(size=11, manuscript::get())\n...\n\n"
              + heading + "\n\n丙。\n")
        compare_math_anchors(root, tool, yu, tex, list("甲乙丙"), .06)


def check_division_limit(root, tool):
    # The English dictionary may divide homeomorphism in mixed prose.
    # Zero disallows that break even with a generous emergency pass.
    source = YU.replace("@", "2").replace("BODY", TEXT)
    source = source.replace("width=83,", "width=83, hyphen_limit=0,")
    original = TEX.replace("@", "2").replace("BODY", TEXT)
    original = original.replace(r"\begin{document}", "\\hyphenpenalty=10000\n\\begin{document}")
    _, yu, exported = typeset(root, tool, source, original)
    if not any("homeomorphism" in s for _, _, s in yu) or r"\hyphenpenalty" in exported:
        raise ValueError((yu, exported))


def check_pages(root, tool, setting, penalty, first_page, lead=8, club=150, widow=150):
    # The last paragraph begins with a divided word. With eight preceding
    # lines, the club penalty of 150 makes 9850 the exact threshold. With
    # seven, the widow penalty can move another line to the second page.
    body = "\n\n".join([f"第{i}段落。" for i in range(1, lead + 1)] + [TEXT])
    if club != 150:
        setting += f" club_penalty={club},"
    if widow != 150:
        setting += f" widow_penalty={widow},"
    source = YU.replace("@", "2").replace("BODY", body)
    source = source.replace("width=83,", f'width=83, height=50.2, folio="none", {setting}')
    original = TEX.replace("@", "2").replace("BODY", body).replace("bottom=25mm", "height=50.2mm")
    original = original.replace(r"\begin{document}", rf"""\brokenpenalty={penalty}
\clubpenalty={club}\widowpenalty={widow}
\begin{{document}}
\pagestyle{{empty}}""")
    tex, yu, exported = typeset(root, tool, source, original)
    for cmd, value in (("clubpenalty", club), ("widowpenalty", widow)):
        if (rf"\{cmd}={value}" in exported) != (value != 150):
            raise ValueError((setting, cmd, exported))
    if (len(yu) != lead + 3 or [p for p, _, _ in yu] != [0]*first_page + [1]*(lead + 3-first_page)
            or not tex[lead][2].endswith("homeomor-") or not tex[lead+1][2].startswith("phism")
            or "".join(s for _, _, s in yu) != body.replace("\n", "")
            or rf"\brokenpenalty={penalty}" not in exported):
        raise ValueError((setting, tex, yu, exported))


def check_local_height(root, tool):
    rows = [f"第{i}段落。" for i in range(1, 25)]
    rows.insert(4, r"\enlarge_page(lines=2)")
    body = "\n\n".join(rows)
    source = YU.replace("@", "2").replace("BODY", body)
    source = source.replace("width=83,", 'width=83, height=50.2, folio="none",')
    raw = body.replace(r"\enlarge_page(lines=2)", r"\enlargethispage{2\baselineskip}")
    original = TEX.replace("@", "2").replace("BODY", raw).replace("bottom=25mm", "height=50.2mm")
    original = original.replace(r"\begin{document}", "\\begin{document}\n\\pagestyle{empty}")
    tex, yu, exported = typeset(root, tool, source, original)
    counts = [sum(page == i for page, _, _ in yu) for i in range(3)]
    if counts[0] != counts[1] + 2 or r"\enlargethispage{2\baselineskip}" not in exported:
        raise ValueError((counts, tex, yu))


def check_fractional_measure(root, tool):
    # Both widths map to the same integer grid in the shaper. TeX fits
    # the 26th character only in the wider column.
    text = "和文の段落を組み立てるときには版面の横幅に合わせて文字の間隔を調整する。"
    for width, count in (("84.188", 25), ("84.1885", 26)):
        tex = TEX.replace("right=102mm", f"width={width}mm").replace("@", "0")
        yu = YU.replace("width=83", f"width={width}").replace("@", "0")
        lines, _, _ = typeset(root, tool, yu.replace("BODY", "\\noindent()\n\n" + text),
                              tex.replace("BODY", r"\noindent " + text))
        if lines[0][2] != text[:count]:
            raise ValueError((width, lines[0]))


def check_inline_math_widths(root, tool):
    # Rounding each math atom to thousandths of an em before
    # measuring the line moves one character off the second line of this example.
    tex = TEX.replace("@", "0").replace("BODY", (
        r"表の第一列には$12\mu$を置き$\mu-\nu$の次の欄には$\mu$と$\mu+\nu$を並べ"
        r"$\mu+\mu+\mu$のように同じ項が重なる場合も読みやすくする。"))
    yu = YU.replace("@", "0").replace("BODY", (
        "表の第一列には$ 12 mu $を置き$ mu-nu $の次の欄には$ mu $と$ mu+nu $を並べ"
        "$ mu+mu+mu $のように同じ項が重なる場合も読みやすくする。"))
    typeset(root, tool, yu, tex)

    # Both closing bars carry a script. In particular, the second
    # absolute value follows an operator where TeX can start a new line.
    line = "ここで単位円の上にある任意の点については$ |x|^2+|y|^2=1 $が成り立つ。したがって両者を同時に評価できる。"
    tex = TEX.replace("@", "0").replace("BODY", line)
    yu = YU.replace("@", "0").replace("BODY", line)
    typeset(root, tool, yu, tex)


def check_js_emergency_stretch(root, tool):
    # jsclasses scans 3zw before selecting the body font. The narrower
    # body value forces the unbreakable formula onto the first line.
    lead, digits = "甲" * 18, "123456789012"
    body = lead + f"$ {digits} $は例である。"
    for em, first in (("", lead), ("2.774", lead + digits)):
        yu = YU.replace("width=83", "width=81.3").replace("BODY", body)
        tex = TEX.replace("right=102mm", "width=81.3mm").replace("BODY", body)
        if not em:
            yu = yu.replace("emergency_stretch=@, ", "")
            tex = tex.replace(r"\setlength{\emergencystretch}{@em}", "")
        lines, _, exported = typeset(root, tool, yu.replace("@", em), tex.replace("@", em))
        if lines[0][2] != first or (r"\emergencystretch" in exported) != bool(em):
            raise ValueError((em, lines, exported))


def check_inline_math_edge(root, tool):
    # A display on each side leaves a full-width line with no paragraph
    # indent. TeX keeps both unbreakable formulas at the end of that line.
    # The first leaves 60.54bp of paper, the second only 10.60bp (< 1em).
    short, long = "甲" * 31, "甲" * 36
    a, b, text = ("1" * 27, "2" * 27, "3" * 27)
    left, right = "4" * 16 + "+", "4" * 10
    samples = [short + f"$ {a} $", long + f"$ {b} $", short + text,
               short + f"$ {left}{right} $"]
    body = "\n\n".join("導入。\n$$ x $$\n" + sample + "は\n$$ y $$" for sample in samples)
    yu = YU.replace("margin=25, width=83,", 'size=11, folio="none",').replace("@", "1")
    yu = yu.replace("BODY", body)
    tex = r"""\documentclass[uplatex,dvipdfmx,11pt]{jsarticle}
\usepackage{amsmath}
\setlength{\emergencystretch}{1em}
\begin{document}
\pagestyle{empty}
BODY
\end{document}
""".replace("BODY", body.replace("$$ x $$", r"\[x\]").replace("$$ y $$", r"\[y\]"))
    original, _, _ = typeset(root, tool, yu.replace("folio=", 'overfull="tex", folio='), tex)

    def margin(pdf, digit):
        data = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        page = ET.fromstring(data).find("page")
        return float(page.get("width")) - max(
            float(x) for ch in page.iter("char") if ch.get("c") == digit
            for x in ch.get("quad").split()[::2])

    def lines(result):
        return [s for _, _, s in result if s not in ("導入。", "x", "y")]

    safe, tight = margin("original.pdf", "1"), margin("original.pdf", "2")
    split = [short + left, right + "は"]
    if (not 0 < tight < 11 * 72 / 72.27 <= safe or
            lines(original) != [short + a, "は", long + b, "は", short + text, "は"] + split):
        raise ValueError((safe, tight, original))
    # Under the default, retain only the safe unbreakable formula. Prose
    # digits still reflow and the break after the binary plus remains legal.
    for setting, first in [('overfull="reflow", ', [short, a + "は"]), ("", [short + a, "は"])]:
        source = yu.replace("folio=", setting + "folio=")
        (root / "article.yu").write_text(source, encoding="utf8")
        run(root, tool, "article.yu", "-o", "native.pdf")
        actual = lines(rows(root, "native.pdf"))
        wanted = first + [long, b + "は", short, text + "は"] + split
        if actual != wanted:
            raise ValueError((setting, wanted, actual))
        if not setting and abs(margin("native.pdf", "1") - safe) > .05:
            raise ValueError((safe, margin("native.pdf", "1")))

    # A Latin suffix prevents the formula from ending the line. A narrow
    # column cannot borrow space from the next column either.
    for cols, prefix, digits, suffix in [(1, short, a, "a"), (2, "甲" * 14, "1" * 15, "")]:
        sample = prefix + "$ " + digits + " $" + suffix + "は"
        source = yu.replace(body, "導入。\n$$ x $$\n" + sample + "\n$$ y $$")
        source = source.replace("jsarticle(", f"jsarticle(columns={cols}, ")
        (root / "article.yu").write_text(source, encoding="utf8")
        run(root, tool, "article.yu", "-o", "native.pdf")
        actual = lines(rows(root, "native.pdf"))
        if actual != [prefix, digits + suffix + "は"]:
            raise ValueError((cols, actual))


def check_scripted_pairs(root, tool):
    # Both sides of the minus in a parenthesized base can stretch or
    # shrink. Operators in the actual script must stay in the script box.
    pairs = [
        ("F((r-c)_+^2)", "F((r-c)_+^2)"),
        ("F((r-c)^2_+)", "F((r-c)^2_+)"),
        ("F((r-c)^(n+1))", "F((r-c)^{n+1})"),
        ("F([a+(r-c)^2]^2)", "F([a+(r-c)^2]^2)"),
        ("F((r-c)_i+(a-b)^2)", "F((r-c)_i+(a-b)^2)"),
        ("F((r-c)^2)_i", "F((r-c)^2)_i"),
        ("x_(r-c)", "x_{r-c}"),
        ("exp(-K(r-c)_+^2 slash 2)", r"\exp(-K(r-c)_+^2/2)"),
        ("|r-c|", "|r-c|"),
        ("|r-c| |x-y|", "|r-c| |x-y|"),
        ("|r-c|W^2", "|r-c|W^2"),
        ('|op("dis")_r S-op("dis")_c T|', r"|\operatorname{dis}_r S-\operatorname{dis}_c T|"),
        ('abs(op("dis")_r S)', r"\lvert\operatorname{dis}_r S\rvert"),
    ]

    def body(index):
        return "\n\n".join(f"ここで関数$ {pair[index]} $の値が条件を満たすことを確かめる。"
                           for pair in pairs)

    tex = TEX.replace(r"\begin{document}", "\\usepackage{amsmath}\n\\begin{document}")
    typeset(root, tool, YU.replace("@", "0").replace("BODY", body(0)),
            tex.replace("@", "0").replace("BODY", body(1)))

    def positions(pdf):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        return sorted((unicodedata.normalize("NFKC", ch.get("c")), float(ch.get("y")), float(ch.get("x")))
                      for ch in ET.fromstring(xml).iter("char") if not ch.get("c").isspace())

    expected = positions("original.pdf")
    actual = positions("native.pdf")
    if sum(c == "r" for c, _, _ in expected) != len(pairs):
        raise ValueError(expected)
    for (c, y, x), (d, v, u) in zip(expected, actual, strict=True):
        if c != d or max(abs(x - u), abs(y - v)) > 0.05:
            raise ValueError(((c, x, y), (d, u, v)))


def check_js_limit_measure(root, tool):
    # The preceding line clears the centered display by just 0.03bp.
    # Rounding each operator with its lower limit loses the short skip.
    # An extra character on the previous line must keep the normal skip.
    tex = HEAD_LIST_TEX.split("上の結果")[0]
    yu = HEAD_LIST_YU.split("上の結果")[0]
    for prefix, anchor in (("", "短"), ("次", "長")):
        tex += "\n\\noindent " + prefix + r"""の$\kappa>0$に対し，
\[
F(\kappa)=\lim_{\varepsilon\downarrow0}\liminf_{n\to\infty}F_n(\kappa+\varepsilon)
=\lim_{\varepsilon\downarrow0}\limsup_{n\to\infty}F_n(\kappa+\varepsilon)
\]
""" + anchor + "。\n\n"
        yu += "\n\\noindent()\n\n" + prefix + """の$ kappa>0 $に対し，

$$ F(kappa)=limits("lim")_(epsilon arrow.b 0)limits("lim inf")_(n -> infinity)F_n(kappa+epsilon)=limits("lim")_(epsilon arrow.b 0)limits("lim sup")_(n -> infinity)F_n(kappa+epsilon) $$

""" + anchor + "。\n\n"
    compare_math_anchors(root, tool, yu, tex + "\\end{document}\n", ["短", "長"], .03)


def check_script_measure(root, tool):
    # A sub-unit error per script accumulates in the first line.
    # In the second, the centered display clears \predisplaysize by
    # less than 0.01bp. Both measures must use the same precision.
    start = HEAD_LIST_TEX.split("上の結果")[0].replace("amsmath,", "amsmath,amssymb,")
    tex = start + ("対象$d_X(x,x')$" * 5) + r"""終。

\noindent ここで$h^2$を用いた場合
\[
  \operatorname{Var}(h^2) \leq 4\mathbb{E}[h^2\lVert\nabla h\rVert_2^2] \leq 4\mathbb{E}[h^2] \leq 20.
\]
最後の文。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + ("対象$ d_X(x,x^prime) $" * 5) + r"""終。

\noindent()

ここで$ h^2 $を用いた場合

$$ op("Var")(h^2) ≤ 4 bb(E)[h^2 fixed(|| ∇ h ||)_2^2] ≤ 4 bb(E)[h^2] ≤ 20. $$

最後の文。
"""
    compare_math_anchors(root, tool, yu, tex, ["終", "最"], .03)


def check_script_runs(root, tool):
    # A lone subscript cancels sigma's italic correction. A superscript
    # keeps it. Both runs have several glyphs in the script-size font.
    start = HEAD_LIST_TEX.split("上の結果")[0]
    tex = (start + (r"添$\sigma_{a,i,n}$" * 5) + "下。\n\n"
           + (r"添$\sigma^{a,i,n}$" * 5) + "上。\n\\end{document}\n")
    yu = (HEAD_LIST_YU.split("上の結果")[0] + ("添$ sigma_(a,i,n) $" * 5)
          + "下。\n\n" + ("添$ sigma^(a,i,n) $" * 5) + "上。\n")
    compare_math_anchors(root, tool, yu, tex, ["下", "上"], .02)


def check_step_caption_spacing(root, tool):
    # Let upTeX insert xkanjiskip before a Japanese caption's counter.
    # A Latin caption instead uses an ordinary word space.
    tex = HEAD_LIST_TEX.split(r"\begin{document}")[0] + r"""\newcounter{card}
\newcounter{stage}
\begin{document}
\noindent\refstepcounter{card}\textbf{カード\thecard：甲}

\noindent\refstepcounter{stage}\textbf{Step \thestage：乙}
\end{document}
"""
    yu = HEAD_LIST_YU.split("jsarticle(")[0] + r"""my card = step_heading(gap=false, "カード", "card")
my stage = step_heading(gap=false, "Step", "stage")
jsarticle(size=11, manuscript::get())
...

\card:first[：甲]

\stage:second[：乙]
"""
    compare_math_anchors(root, tool, yu, tex, ["甲", "乙"], .08)
    run(root, tool, "article.yu", "-o", "returned.tex")
    exported = (root / "returned.tex").read_text()
    assert r"\textbf{カード\csname" in exported and r"\textbf{Step \csname" in exported


def check_small_bold(root, tool):
    # At 11pt the 9pt face is magnified to 9.82bp. Rounding the
    # physical size to choose the face incorrectly selects cmbx10.
    for n, command in [(7, "scriptsize"), (8, "footnotesize"), (9, "small")]:
        tex = (HEAD_LIST_TEX.split("上の結果")[0] + "\\" + command + "\n"
               + r"\noindent\textbf{well-definedness.}" + "\n\\end{document}\n")
        yu = (HEAD_LIST_YU.split("上の結果")[0] + rf"\body_font({n})"
              + "\n\n" + r"\noindent()" + "\n\n" + r"\strong[well-definedness.]" + "\n")
        compare_math_anchors(root, tool, yu, tex, ["w", "."], .08)


def compare_math_anchors(root, tool, yu, tex, anchors, tolerance):
    (root / "article.yu").write_text(yu, encoding="utf8")
    (root / "original.tex").write_text(tex, encoding="utf8")
    run(root, tool, "article.yu", "-o", "native.pdf")
    run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "original.tex")
    run(root, "dvipdfmx", "-q", "original.dvi")

    def positions(name):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name + ".pdf")
        return [(c, float(ch.get("x")), float(ch.get("y"))) for ch in ET.fromstring(xml).iter("char")
                if (c := unicodedata.normalize("NFKC", ch.get("c"))) in anchors]

    ref, actual = positions("original"), positions("native")
    if [c for c, _, _ in ref] != anchors or len(actual) != len(ref) or any(
            c != d or max(abs(x - u), abs(y - v)) > tolerance
            for (c, x, y), (d, u, v) in zip(ref, actual)):
        raise ValueError((ref, actual))


def check_js_limit_heights(root, tool):
    # Small errors in the x-height of an upper limit add up across
    # displays. The last capital is a control with a different height.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + "甲\n"
    yu = HEAD_LIST_YU.split("上の結果")[0] + "甲\n\n"
    for limit, mark in zip("mnxN", "乙丙丁戊"):
        tex += rf"\[\sum_{{i=1}}^{limit} i\]" + f"\n{mark}\n"
        yu += f"$$ sum_(i=1)^{limit} i $$\n\n{mark}\n\n"
    compare_math_anchors(root, tool, yu, tex + "\\end{document}\n", list("甲乙丙丁戊"), .015)

    # At the 7pt nucleus under inf, cmex7 requires 1.36pt between
    # the 5pt scripts. A 0.16em OpenType gap leaves the following
    # text about 0.26bp too high. Include unpaired controls.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + "甲\n"
    yu = HEAD_LIST_YU.split("上の結果")[0] + "甲\n\n"
    for limit, mark in zip(("B^2", "B_-", "B^2_-", "B^2_-"), "乙丙丁戊"):
        tex += rf"\[\inf_{{x\in {limit}}} f(x)\]" + f"\n{mark}\n"
        yu += f'$$ limits("inf")_(x in {limit}) f(x) $$\n\n{mark}\n\n'
    compare_math_anchors(root, tool, yu, tex + "\\end{document}\n", list("甲乙丙丁戊"), .035)


def check_js_scripted_accents(root, tool):
    # TeX attaches scripts to a single letter before stacking its
    # accent. For a compound nucleus the scripts see the full height.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + "甲"
    yu = HEAD_LIST_YU.split("上の結果")[0] + "甲"
    for source, formula, mark in [
            (r"\widehat G", "widehat(G)", "乙"),
            (r"\widetilde X", "widetilde(X)", "丙"),
            (r"\widehat{\operatorname{Wg}}", 'widehat(op("Wg"))', "丁")]:
        tex += rf"$z_j$\[{source}_{{n,k}}^K\]" + f"\n{mark}"
        yu += f"$ z_j $\n\n$$ {formula}_(n,k)^K $$\n\n{mark}"
    # A binary symbol, a relation and a named operator stay boxed.
    # The ordinary symbol \bot has the same glyph as the relation \perp.
    tex += (r"\[\widehat{\oplus}^K \widehat{\perp}^K \widehat{\bot}^K"
            r" \widehat{\operatorname{X}}^K\]" + "\n戊")
    yu += '\n\n$$ widehat(⊕)^K widehat(perp)^K widehat(bot)^K widehat(op("X"))^K $$\n\n戊'
    compare_math_anchors(root, tool, yu, tex + "\\end{document}\n",
                         list("甲GKk乙XKk丙WgKk丁KKKXK戊"), .04)

    # amsfonts chooses the accent family in text style. A(n) exceeds
    # two em in that test even when the substack itself is much smaller.
    tex = HEAD_LIST_TEX.split("上の結果")[0].replace("amsmath,", "amsmath,amssymb,") + "甲\n"
    yu = HEAD_LIST_YU.split("上の結果")[0] + "甲\n\n"
    for command, arg, mark in [("widehat", "A(n)", "乙"), ("widetilde", "M(n)", "丙")]:
        tex += rf"\[\sum_{{\substack{{k\in \{command}{{{arg}}}\\ k(-1)=-I}}}}x_k\]" + f"\n{mark}\n"
        yu += f"$$ sum_(substack(k in {command}({arg}); k(-1)=-I))x_k $$\n\n{mark}\n\n"
    compare_math_anchors(root, tool, yu, tex + "\\end{document}\n", list("甲乙丙"), .025)
    # amsmath alone keeps the kernel's CMEX accents, including under
    # the sum. Only the document setting changes in the Yumark source.
    compare_math_anchors(root, tool, yu.replace("size=11,", "size=11, amsfonts=false,"),
                         tex.replace("amssymb,", "") + "\\end{document}\n", list("甲乙丙"), .025)
    if not os.environ.get("TEX_SYMBOLS"):
        return

    # aLO and hpK straddle two em. AQU and acq are just below the
    # next size in AMSb and CMEX. x also exercises the OML skew kern.
    tex = HEAD_LIST_TEX.split("上の結果")[0].replace("amsmath,", "amsmath,amssymb,") + "甲\n"
    yu = HEAD_LIST_YU.split("上の結果")[0] + "甲\n\n"
    for word in ("aLO", "hpK", "AQU", "acq", "x"):
        tex += rf"\[\widehat{{{word}}}\quad\widetilde{{{word}}}\]" + "\n"
        letters = " ".join(word)
        yu += f"$$ widehat({letters}) quad widetilde({letters}) $$\n\n"
    compare_math_anchors(root, tool, yu, tex + "\\end{document}\n", ["甲"], .03)

    def accents(name):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name + ".pdf")
        return [(float(c.get("x")), float(c.get("y")))
                for font in ET.fromstring(xml).iter("font") for c in font.iter("char")
                if font.get("name").startswith(("CMEX", "MSBM")) or c.get("c") in ("\u0302", "\u0303")]

    ref, actual = accents("original"), accents("native")
    if len(ref) != 10 or len(actual) != 10 or any(
            max(abs(x - u), abs(y - v)) > .05 for (x, y), (u, v) in zip(ref, actual)):
        raise ValueError((ref, actual))


def check_js_math_arrows(root, tool):
    # In TeX each relation combines several glyphs. Check the following
    # letter at both sizes and preserve a single searchable arrow.
    tex = HEAD_LIST_TEX.split("上の結果")[0]
    yu = HEAD_LIST_YU.split("上の結果")[0]
    arrows = [("mapsto", "mapsto"), ("longmapsto", "arrow.r.bar.long"),
              ("hookrightarrow", "arrow.r.hook"), ("hookleftarrow", "arrow.l.hook")]
    for command, symbol in arrows:
        tex += rf"写像 $X\{command} Y$ と添字 $Z_{{X\{command} Y}}$。" + "\n\n"
        yu += f"写像 $ X {symbol} Y $ と添字 $ Z_(X {symbol} Y) $。\n\n"
    tex += r"条件 $P\text{和Borelあいうえお，}Q$。" + "\n\\end{document}\n"
    yu += '条件 $ P "和Borelあいうえお，" Q $。\n'
    compare_math_anchors(root, tool, yu, tex, ["Y"] * 8 + ["Q"], .05)
    xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", "native.pdf")
    signs = "".join(c.get("c") for c in ET.fromstring(xml).iter("char") if c.get("c") in "↦⟼↪↩")
    if signs != "↦↦⟼⟼↪↪↩↩":
        raise ValueError(signs)


def check_js_text_fractions(root, tool):
    # Verify the next letter, including cases with inter-script glue.
    body = "一3½A二¼三¾X½四1¼a2½b3¾c"
    controls = {"¼": r"\textonequarter{}", "½": r"\textonehalf{}", "¾": r"\textthreequarters{}"}
    tex = HEAD_LIST_TEX.split("上の結果")[0] + body.translate(str.maketrans(controls)) + "\n\\end{document}\n"
    yu = HEAD_LIST_YU.split("上の結果")[0] + body + "\n"
    compare_math_anchors(root, tool, yu, tex, list("A二三X四abc"), .03)
    xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", "native.pdf")
    symbols = "".join(c.get("c") for c in ET.fromstring(xml).iter("char") if c.get("c") in controls)
    if symbols != "½¼¾½¼½¾":
        raise ValueError(symbols)
    run(root, tool, "article.yu", "-o", "export.tex")
    exported = (root / "export.tex").read_text(encoding="utf8")
    if body.translate(str.maketrans(controls)) not in exported:
        raise ValueError(exported)


def check_ja_fractions(root, tool):
    # Both scripts occur in a single line. upTeX takes literals through
    # the JFM, but the text commands through the Latin text font.
    body = "一3½.1A二¼三¾X½四1¼a2½b3¾c"
    commands = {"¼": r"\ja_quarter;", "½": r"\ja_half;", "¾": r"\ja_three_quarters;"}
    tex = HEAD_LIST_TEX.split("上の結果")[0] + body + r"と3\textonehalf{}Z。" + "\n\\end{document}\n"
    yu = HEAD_LIST_YU.split("上の結果")[0] + body.translate(str.maketrans(commands)) + "と3½Z。\n"
    compare_math_anchors(root, tool, yu, tex, list("A二三X四abcZ"), .03)
    run(root, tool, "article.yu", "-o", "export.tex")
    exported = (root / "export.tex").read_text(encoding="utf8")
    if body + r"と3\textonehalf{}Z。" not in exported:
        raise ValueError(exported)


def check_math_italic_pairs(root, tool):
    # OML d has both positive and negative kerns. A script on
    # the right letter leaves the kern in place, one on d blocks it.
    cases = [
        ("d f_epsilon -> d f", r"df_{\varepsilon}\to df"),
        ("d Y+d Z+d j^2", "dY+dZ+dj^2"),
        ("X_(d f)+X_(d Y)", "X_{df}+X_{dY}"),
        ("d_1 f+d thin f+upright(d) f", r"d_1f+d\,f+\mathrm{d}f"),
    ]
    def body(i):
        return "\n\n".join("式$ " + case[i] + " $終。" for case in cases)

    tex = HEAD_LIST_TEX.split("上の結果")[0] + body(1) + "\n\\end{document}\n"
    yu = HEAD_LIST_YU.split("上の結果")[0] + body(0) + "\n"
    compare_math_anchors(root, tool, yu, tex, list("ff終YZj終fY終fff終"), .05)


def check_wide_before_bars(root, tool):
    # A break opportunity after \qquad must preserve the comma's 3mu
    # space before an opening bar, and add it only once before a letter.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""\[a,\qquad |x|\]
\[a,\qquad \|x\|\]
\[a,\qquad b\]
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + """$$ a,wide |x| $$

$$ a,wide || x || $$

$$ a,wide b $$
"""
    compare_math_anchors(root, tool, yu, tex, list("axaxab"), .08)


def check_inline_atom_spacing(root, tool):
    # Check the line and position of the script in each example.
    # The ellipsis is three glyphs in dvipdfmx and one in Yumark.
    cases = [
        (7, 'f(A_1 union dots union A_q)', r'f(A_1\cup\dots\cup A_q)'),
        (9, 'U_n prec.eq_(upright(ab)) V_n', r'U_n\preceq_{\mathrm{ab}} V_n'),
        (11, 'x =^p y', r'x=^p y'),
        (8, '(limits("min")fixed(brace.l d_(Y_j)(a_(j i),y),D brace.r))_k',
         r'(\min\{d_{Y_j}(a_{ji},y),D\})_k'),
    ]

    def body(index):
        return "\n\n".join("ここで前の条件を満たしている"[:n] + "$ " + case[index] + " $が成り立つことを示す。"
                           for n, *case in cases)

    tex = TEX.replace(r"\begin{document}", "\\usepackage{amsmath,amssymb}\n\\begin{document}")
    compare_math_anchors(root, tool, YU.replace("@", "0").replace("BODY", body(0)),
                         tex.replace("@", "0").replace("BODY", body(1)), ["q", "b", "p", "k"], .05)


def check_inline_limit_groups(root, tool):
    # All three lines fit up to the outer minus. The plus in T_{M+1}
    # belongs to the subscript and must not offer another cut.
    prefix = "一様収束から無限列に関する"
    examples = [(12, 'limits("sup")_(T_M)', r"\sup_{T_M}"),
                (13, 'limits("inf")', r"\inf"),
                (11, 'limits("sup")_(T_(M+1))', r"\sup_{T_{M+1}}")]
    yu, tex = [], []
    for n, name, command in examples:
        yu.append(prefix[:n] + '$ limits("max")fixed(brace.l ' + name
                  + ' |g(T,A_n)-f(T)|,1 slash (M+1) brace.r) $であることがわかる。')
        tex.append(prefix[:n] + r"$\max\{" + command
                   + r" |g(T,A_n)-f(T)|,1/(M+1)\}$であることがわかる。")
    lines, _, _ = typeset(root, tool, YU.replace("@", "0").replace("BODY", "\n\n".join(yu)),
                          TEX.replace("@", "0").replace("BODY", "\n\n".join(tex)))
    if sum(text.endswith("−") for _, _, text in lines) != len(examples):
        raise ValueError(lines)


def check_inline_pair_skips(root, tool):
    # The math skip in the second pair must leave both breaks available.
    # The longer Japanese prefix forces an earlier cut the second time.
    def body(expr):
        return "\n\n".join("甲" * n + "$ " + expr + " $となることを確かめる。"
                           for n in (18, 19))

    yu = YU.replace("@", "0").replace("BODY", body("A(x+y)(thin u+v)"))
    tex = TEX.replace("@", "0").replace("BODY", body(r"A(x+y)(\,u+v)"))
    compare_math_anchors(root, tool, yu, tex, list("Axyuv" * 2), .05)


def check_inline_set_space(root, tool):
    # A literal space after the comma must not hide the break after
    # a binary or relation sign in a short set.
    prefix = "ここで次の条件を満たしている点の全体を集めた集合"

    def body(elem):
        return "\n\n".join(prefix[:n] + "$ " + elem + " $を考えることで結論が従う。"
                           for n in (15, 16))

    tex = TEX.replace(r"\begin{document}", "\\usepackage{amsmath}\n\\begin{document}")
    lines, _, _ = typeset(root, tool,
                          YU.replace("@", "0").replace("BODY", body('fixed(brace.l x:x>0," "x-a<b brace.r)')),
                          tex.replace("@", "0").replace("BODY", body(r"\{x:x>0,\text{ }x-a<b\}")))
    if [s[-1] for _, _, s in lines if s.startswith("ここで")] != ["<", "−"]:
        raise ValueError(lines)


def check_inline_set_text(root, tool):
    # A Japanese condition is indivisible. Relations before the
    # condition remain breakable inside ordinary TeX braces.
    def line(n, formula):
        return "甲" * n + "$ " + formula + " $を集めたものとする。"

    tex = TEX.replace(r"\begin{document}", "\\usepackage{amsmath}\n\\begin{document}")
    original = "\n\n".join(line(n, r"A=\{a\in B:a\text{は正の数}\}") for n in (17, 19))
    body = "\n\n".join(line(n, 'A=fixed(brace.l a in B:a"は正の数" brace.r)')
                       for n in (17, 19))
    lines, _, _ = typeset(root, tool, YU.replace("@", "0").replace("BODY", body),
                          tex.replace("@", "0").replace("BODY", original))
    if [s[-1] for _, _, s in lines if s.startswith("甲")] != [":", "∈"]:
        raise ValueError(lines)

    def right_braces(name):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name + ".pdf")
        return [float(ch.get("x")) for ch in ET.fromstring(xml).iter("char") if ch.get("c") == "}"]

    ref, actual = right_braces("original"), right_braces("native")
    if len(ref) != 2 or len(actual) != 2 or any(abs(x-y) > .05 for x, y in zip(ref, actual)):
        raise ValueError((ref, actual))
    check_export_rows(root, lines)


def inline_article(width, definitions=""):
    tex = PTEX_TEX.replace("@", "11").replace("amsmath", "amsmath,amssymb").replace(
        "margin=25mm", f"top=25mm,left=25mm,textwidth={width}mm")
    yu = YU.split("jsarticle(")[0] + definitions + (
        f'article(stock="a4", size=11, margin=25, width={width}, folio="none", manuscript::get())\n...\n')
    return yu, tex


def check_article_proof_label(root, tool):
    # The proof begins after the class labelsep (.5em in article).
    # Its value coincides with amsthm's standard 5pt headsep only at 10pt.
    for size in (10, 11, 12):
        yu, tex = inline_article(130, 'my proof = newproof "Proof"\n')
        yu = yu.replace("size=11", f"size={size}") + "\n\\proof:\n    Zero.\n"
        tex = tex.replace("11pt", f"{size}pt").replace("amssymb", "amssymb,amsthm")
        tex += r"\begin{proof}Zero.\end{proof}\end{document}"
        compare_math_anchors(root, tool, yu, tex, ["P", "Z"], .06)


def check_article_abstract_wrapping(root, tool):
    # This all-ASCII abstract needs a discretionary break in the
    # second line. A locally better fit changes the next two lines.
    paragraph = ("A map of a small town is drawn twice, first on a square grid and then on a triangular grid. "
                 "We compare the distance between two points on the map with the length of the shortest path "
                 "along the streets. A change in the direction of a single street can affect many of these "
                 "paths. We describe a procedure for finding the affected pairs without computing all of the "
                 "distances again. The same construction also works for a network with several connected components.")
    yu, tex = inline_article(110)
    yu += '\n\\abstract(name="Abstract"):\n    ' + paragraph + '\n\nBody.\n'
    tex += "\n\\begin{abstract}" + paragraph + "\\end{abstract}\nBody.\n\\end{document}\n"
    lines, _, _ = typeset(root, tool, yu, tex)
    if len(lines) != 10 or not lines[2][2].endswith("dis-"):
        raise ValueError(lines)


def check_binary_operator_spacing(root, tool):
    # The same triangle receives two medium spaces only in binary
    # position. Check its width at both boundaries and before a relation.
    examples = [
        ("A triangle.t B", r"A\triangle B"),
        ("A bin(triangle.t) B", r"A\mathbin{\triangle}B"),
        ("A bin(+) B", r"A\mathbin{+}B"),
        ("A bin(a+b) B", r"A\mathbin{a+b}B"),
        (r"A \Triangle; B", r"A\mathbin{\triangle}B"),
        (r"A \Triangle;_i B", r"A\mathbin{\triangle}_i B"),
        (r"A \Pair; B", r"A\mathbin{a+b}B"),
        (r"A (B \Triangle; C)", r"A(B\mathbin{\triangle}C)"),
        ("A bin(negthin compose negthin) B", r"A\mathbin{\!\circ\!}B"),
        ("bin(triangle.t) B", r"\mathbin{\triangle}B"),
        ("A bin(triangle.t)", r"A\mathbin{\triangle}"),
        ("A bin(triangle.t) =B", r"A\mathbin{\triangle}=B"),
        ("A bin(triangle.t)_i B", r"A\mathbin{\triangle}_i B"),
        ("A (B_l bin(triangle.t) q^(-1)(D_l))", r"A(B_l\mathbin\triangle q^{-1}(D_l))"),
    ]
    yu, tex = inline_article(130, "my Triangle = '$bin(triangle.t)$\nmy Pair = '$bin(a+b)$\n")
    for atom, command in examples:
        yu += "\n\\noindent()\n\n$ " + atom + " $ Z.\n"
        tex += r"\noindent $" + command + "$ Z.\n\n"
    compare_math_anchors(root, tool, yu, tex + "\\end{document}\n", ["Z"] * len(examples), .05)


def check_fixed_set_operators(root, tool):
    # A fixed brace must not freeze the glue around +, : or < simply
    # because a sum has a subscript or an integral contains thin space.
    for width in (58, 70):
        yu, tex = inline_article(width)
        yu += ("\n\\noindent()\n\nHere is $ A=fixed(brace.l x+sum_(i=1)^n z_i:x<X brace.r) $"
               " and more words after the set.\n")
        tex += (r"\noindent Here is $A=\{x+\sum_{i=1}^n z_i:x<X\}$"
                r" and more words after the set.\end{document}")
        compare_math_anchors(root, tool, yu, tex, ["A", "+", "X"], .08)
    for width in (65, 70, 80):
        yu, tex = inline_article(width)
        # At 70mm TeX chooses an overfull first line ending at \le.
        if width == 70:
            yu = yu.replace("article(", 'article(overfull="tex", ')
        yu += ('\n\\noindent()\n\nHere is $ A=fixed(brace.l u in C(X):integral u thin d x=0,'
               '" "u(X)<=1 brace.r) $ and more words after the set.\n')
        tex += (r"\noindent Here is $A=\{u\in C(X):\int u\,d x=0,\text{ }u(X)\le1\}$"
                r" and more words after the set.\end{document}")
        compare_math_anchors(root, tool, yu, tex, ["A", "X", "x", "X"], .08)
        # A control space after the comma must also leave all four
        # relations of the enclosing set available for justification.
        compare_math_anchors(root, tool, yu.replace('" "u(X)', 'space u(X)'),
                             tex.replace(r"\text{ }u(X)", r"\ u(X)"), ["A", "X", "x", "X"], .08)


def check_inline_set_macros(root, tool):
    # A quoted variable inside a set must leave the same breakpoints
    # as the written-out atom, including after a set-builder colon.
    definitions = r"""my Base = '$E$
my Indexed = '$frak(O)_E$
my Power = '$E^2$
my Both = '$E_i^2$
"""
    atoms = [("E", "E"), (r"\Base;", "E"),
             ("frak(O)_E", r"\mathfrak{O}_E"), (r"\Indexed;", r"\mathfrak{O}_E"),
             (r"\Power;", "E^2"), (r"\Both;", "E_i^2")]
    for width, end in ((38, ":"), (46, "≤")):
        yu, tex = inline_article(width, definitions)
        for name, literal in atoms:
            tex += r"\noindent $A(X,Y)=\{x\in " + literal + r":x\le y\}$." + "\n\n"
            yu += "\n\\noindent()\n\n$ A(X,Y)=fixed(brace.l x in " + name + ":x <= y brace.r) $.\n"
        lines, _, _ = typeset(root, tool, yu, tex + "\\end{document}\n")
        if [s[-1] for _, _, s in lines if s.startswith("A(X,Y)=")] != [end] * len(atoms):
            raise ValueError((width, lines))


def check_inline_group_colons(root, tool):
    # At 40 mm the narrower mapping colon fits without a break.
    # At 38 mm both equations must be able to break after the inequality.
    for width, endings in ((40, ["≥", "."]), (38, ["≥", "≥"])):
        yu, tex = inline_article(width)
        for mark, command in ((":", ":"), (" colon ", r"\colon ")):
            tex += r"\noindent $A(X,Y)=\sigma(f_j" + command + r"j\ge1)$." + "\n\n"
            yu += "\n\\noindent()\n\n$ A(X,Y)=sigma (f_j" + mark + "j >= 1) $.\n"
        lines, _, _ = typeset(root, tool, yu, tex + "\\end{document}\n")
        if [s[-1] for _, _, s in lines if s.startswith("A(X,Y)=")] != endings:
            raise ValueError((width, lines))


def check_inline_implications(root, tool):
    # The shorter prefix fits P and Q on one line. One more character
    # pushes Q to the next line and discards both skips after the arrow.
    prefix = "この前提が満たされるとき区間上で次の条件が成り立つ"

    def body(tex):
        return "\n\n".join(
            prefix[:n] + "$P" + ("\\" if tex else " ") + op + " Q$であるとする。"
            for op in ("iff", "implies", "impliedby") for n in (19, 20))

    tex = TEX.replace(r"\begin{document}", "\\usepackage{amsmath}\n\\begin{document}")
    (root / "original.tex").write_text(tex.replace("@", "0").replace("BODY", body(True)), encoding="utf8")
    yu = YU.replace("@", "0").replace("BODY", body(False))
    (root / "article.yu").write_text(yu, encoding="utf8")
    run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "original.tex")
    run(root, "dvipdfmx", "-q", "original.dvi")
    run(root, tool, "article.yu", "-o", "native.pdf")

    def positions(pdf):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        return [(float(c.get("x")), float(c.get("y"))) for c in ET.fromstring(xml).iter("char")
                if unicodedata.normalize("NFKC", c.get("c")) in ("P", "Q")]

    expected, actual = positions("original.pdf"), positions("native.pdf")
    if len(expected) != 12 or any(
            (expected[i][1] == expected[i + 1][1]) != (i % 4 == 0) for i in range(0, 12, 2)):
        raise ValueError(expected)
    for (x, y), (u, v) in zip(expected, actual, strict=True):
        if max(abs(x - u), abs(y - v)) > .05:
            raise ValueError((expected, actual))


def check_lesson_glue(root, tool):
    # A fixed page is three points too tall including the depth of g.
    # Only the first and third equations have elastic skips. Neither the
    # two fixed short skips nor the ordinary line gaps should shrink.
    tex = r"""\documentclass[uplatex,dvipdfmx,nomag*,11pt,a4paper]{jsarticle}
\usepackage[left=25mm,width=83mm,top=25mm,height=57.5mm]{geometry}
\usepackage{amsmath}
\setlength{\parskip}{2pt}
\setlength{\parindent}{0pt}
\AtBeginDocument{\abovedisplayskip=7pt plus 2pt minus 1pt
  \belowdisplayskip=7pt plus 2pt minus 1pt
  \abovedisplayshortskip=5pt \belowdisplayshortskip=6pt}
\begin{document}
\pagestyle{empty}
甲あいうえおかきくけこ。
\[x=1\]
乙。
\[y=2\]
丙あいうえおかきくけこ。
\[z=3\]
丁。

戊。$g$
"""
    yu = YU.split("jsarticle(")[0] + r"""jsarticle(
    size=11, magnify=false, fixed=true, margin=25, width=83, height=57.5,
    parskip=2, parindent=0, display_spacing=(7,2,1), short_above=5,
    short_below=6, custom=true, folio="none", manuscript::get())
...

甲あいうえおかきくけこ。
$$ x=1 $$

乙。
$$ y=2 $$

丙あいうえおかきくけこ。
$$ z=3 $$

丁。

戊。$ g $
"""
    for forced in (True, False):
        end = r"\newpage 己。" if forced else ""
        tail = "\n\\newpage()\n\n己。\n" if forced else ""
        marks = list("甲乙丙丁戊己" if forced else "甲乙丙丁戊")
        compare_math_anchors(root, tool, yu + tail, tex + end + r"\end{document}", marks, .12)

    # With the last display at the foot, the shorter sheet breaks
    # before its below skip. The taller one can shrink all four skips.
    for height in ("48.7", "51"):
        source = tex.split("丁。")[0].replace("甲", "序。\n\n甲").replace("57.5", height)
        sheet = yu.split("丁。")[0].replace("甲", "序。\n\n甲").replace("57.5", height)
        compare_math_anchors(root, tool, sheet + "\\newpage()\n\n己。\n",
                             source + r"\newpage 己。\end{document}", list("序甲乙丙己"), .12)


def check_display_boundaries(root, tool):
    # A theorem's closing skip and the final display precede the
    # heading's null box. A list immediately after it has no topsep.
    tex = HEAD_LIST_TEX.split("上の結果")[0].replace("topsep=0.4em", "topsep=1.2em") + r"""甲。
\begin{lemma}
乙。
\[x=y\]
\end{lemma}
\section*{丙}
\begin{enumerate}
\item 丁。
\item 戊。
\end{enumerate}
己。
\begin{lemma}
庚。
\[\begin{aligned}x&=a\\&=b\\&=c\end{aligned}\]
\end{lemma}
\paragraph{辛}壬。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + r"""甲。

\lemma:
    乙。
    $$ x=y $$

\section_title[丙]

\enumerate(spacing=0.25, margin=2, around=1.2):
    1. 丁。

    2. 戊。

己。

\lemma:
    庚。
    $$ aligned(x & =a; & =b; & =c) $$

\paragraph_title[辛]壬。
"""
    compare_math_anchors(root, tool, yu, tex, list("甲乙丙丁戊己庚辛壬"), .08)

    # Each list boundary replaces the preceding 9pt display skip.
    # Counting its cancelled shrink would fit the last line on page 1.
    tex = TEX.replace("@", "0").replace("bottom=25mm", "height=51.5mm")
    tex = tex.replace(r"\begin{document}", "\\usepackage{enumitem}\n\\begin{document}")
    tex = tex.replace("BODY", r"""\pagestyle{empty}
甲。
\[x=y\]
\begin{enumerate}[topsep=1.2em,itemsep=1.1em]
\item 乙。
\[y=z\]
\item 丙。
\[u=v\]
\end{enumerate}
丁。

戊。""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, height=51.5, folio="none",')
    yu = yu.replace("BODY", r"""甲。
$$ x=y $$

\enumerate(spacing=1.1, around=1.2):
    1. 乙。
        $$ y=z $$

    2. 丙。
        $$ u=v $$

丁。

戊。""")
    compare_math_anchors(root, tool, yu, tex, list("甲乙丙丁戊"), .08)


def check_caption_first(root, tool):
    # Both sizes keep the same belowcaptionskip. The penalty following
    # the float keeps the opening skip of the next theorem or proof.
    for small, env in ((False, "lemma"), (True, "proof")):
        tex = HEAD_LIST_TEX.split("上の結果")[0].replace("amsmath,", "booktabs,amsmath,")
        tex += r"""甲。\par
\begin{table}[htbp]
\centering
\caption{乙}
""" + (r"\small" if small else "") + r"""
\begin{tabular}{@{}ll@{}}
\toprule
丙 & 丁 \\
\midrule
戊 & 己 \\
\bottomrule
\end{tabular}
\end{table}
""" + rf"""\begin{{{env}}}庚。\end{{{env}}}
辛。
\end{{document}}
"""
        yu = "use std::mark::tabular::{*, table, row}\n" + HEAD_LIST_YU.split("上の結果")[0]
        yu = yu.replace("jsarticle(", 'my proof = newproof "Proof"\njsarticle(')
        yu += r"""甲。

\table_block(place="htbp"):
    \tablecaption:
        乙

""" + ("    \\body_font(9)\n\n" if small else "")
        size = "size=9, " if small else ""
        yu += rf"""    \table({size}left=0, right=0)[l,l]:
        \row(above="top")[丙 & 丁]

        \row(above="mid", below="bottom")[戊 & 己]

\{env}:
    庚。

辛。
"""
        compare_math_anchors(root, tool, yu, tex, list("甲乙丙丁戊己庚辛"), .08)
        # A fixed [H] float has no intervening penalty.
        fixed_tex = tex.replace("booktabs,", "booktabs,float,").replace("[htbp]", "[H]")
        fixed_yu = yu.replace('place="htbp"', 'place="H"')
        compare_math_anchors(root, tool, fixed_yu, fixed_tex, list("甲乙丙丁戊己庚辛"), .08)


def check_statement_glue(root, tool):
    # The skips of two consecutive statements coalesce. An ordinary
    # paragraph following the second one adds its own \parskip.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""\setlength{\parskip}{2.5pt}
甲。
\begin{lemma}乙。\end{lemma}
\begin{lemma}丙。\end{lemma}
丁。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0].replace("jsarticle(", "jsarticle(parskip=2.5, ") + r"""甲。

\lemma:
    乙。

\lemma:
    丙。

丁。
"""
    compare_math_anchors(root, tool, yu, tex, list("甲乙丙丁"), .06)

    # Both lists close before the section's null box. Test either
    # side of the point at which the inner topsep becomes larger.
    for gap in ("0.4", "1.2"):
        tex = HEAD_LIST_TEX.split("上の結果")[0].replace("topsep=0.4em", "topsep=" + gap + "em") + r"""甲。
\begin{lemma}
乙。
\begin{enumerate}
\item 丙。
\item 丁。
\end{enumerate}
\end{lemma}
\section*{戊}
己。
\end{document}
"""
        yu = HEAD_LIST_YU.split("上の結果")[0] + r"""甲。

\lemma:
    乙。

    \enumerate(spacing=0.25, margin=2, around=""" + gap + r"""):
        1. 丙。

        2. 丁。

\section_title[戊]

己。
"""
        compare_math_anchors(root, tool, yu, tex, list("甲乙丙丁戊己"), .06)


def check_theorem_math_text(root, tool):
    # \text inherits the theorem's face. The same literal in prose
    # stays upright, even when its only neighbour is a math space.
    tex = TEX.replace("@", "0").replace(r"\begin{document}", r"""\usepackage{amsmath,amsthm}
\newtheorem{lemma}{補題}
\begin{document}""").replace("BODY", r"""定義域は$x\ \text{on }T$とする。
\begin{lemma}同じ$x\ \text{on }T$を考える。\end{lemma}""")
    yu = YU.replace("@", "0").replace("jsarticle(", r"""my lemma = newtheorem("補題", "lemma", "document")
jsarticle(""").replace("BODY", r"""定義域は$ x" ""on "T $とする。

\lemma:
    同じ$ x" ""on "T $を考える。""")
    typeset(root, tool, yu, tex)

    def words(name):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name)
        return [(float(c.get("x")), "Italic" in font.get("name") or "CMTI" in font.get("name"))
                for font in ET.fromstring(xml).iter("font") for c in font.iter("char")
                if c.get("c") in ("o", "n")]

    expected, actual = words("original.pdf"), words("native.pdf")
    if [italic for _, italic in expected] != [False, False, True, True]:
        raise ValueError(expected)
    for (x, a), (u, b) in zip(expected, actual, strict=True):
        if a != b or abs(x - u) > .1:
            raise ValueError((expected, actual))


def check_theorem_head_spacing(root, tool):
    # Justification shares its adjustment with amsthm's headsep.
    # A short final line keeps the natural width.
    sentence = "写像が連続となるための条件は次の通りであることが分かるので結論が従う。"
    tex = HEAD_LIST_TEX.split("上の結果")[0] + "".join(
        r"\begin{lemma}[閉集合]" + text + "\\end{lemma}\n"
        for text in (sentence, "写像は連続である。")) + "\\end{document}\n"
    yu = HEAD_LIST_YU.split("上の結果")[0] + "".join(
        '\\lemma(title="閉集合"):\n    ' + text + "\n\n"
        for text in (sentence, "写像は連続である。"))
    typeset(root, tool, yu, tex)

    def starts(name):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name)
        return [float(ch.get("x")) for ch in ET.fromstring(xml).iter("char") if ch.get("c") == "写"]

    original, native = starts("original.pdf"), starts("native.pdf")
    if len(original) != 2 or abs(original[0] - original[1]) < .1 or any(
            abs(a - b) > .03 for a, b in zip(original, native, strict=True)):
        raise ValueError((original, native))


def check_proof_title_shape(root, tool):
    # Justification may change the word spaces in the body, but the
    # words in the label have already been set in a natural-width box.
    long_body = "この行に続く文章を長くして段落を両端ぞろえにする。" * 2
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""前の段落。
\begin{proof}[\textup{[First case]}]First body.\end{proof}
\begin{proof}[\textup{Done?}]Second body.\end{proof}
\begin{proof}[{{A [third] case}}]Third body.\end{proof}
\begin{proof}Last body.\end{proof}
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0].replace("jsarticle(", 'my proof = newproof "Proof"\njsarticle(') + r"""前の段落。

\proof(title="[First case]", upright=true):
    First body.

\proof(title="Done?", upright=true):
    Second body.

\proof(title="A [third] case"):
    Third body.

\proof:
    Last body.
"""
    yu = yu.replace("First body.", long_body)
    tex = tex.replace("First body.", long_body)
    _, _, export = typeset(root, tool, yu, tex)
    for title in (r"\textup{[First case]}", r"\textup{Done?}", "{{A [third] case}}"):
        if r"\begin{proof}[" + title + "]" not in export:
            raise ValueError(export)
    run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "export.tex")
    run(root, "dvipdfmx", "-q", "export.dvi")

    def positions(name):
        doc = ET.fromstring(run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name))
        # The two PDF writers emit the folio in a different order.
        return sorted(((c.get("c"), float(c.get("x")), float(c.get("y")))
                       for c in doc.iter("char") if c.get("c").isascii() and not c.get("c").isspace()),
                      key=lambda item: (round(item[2]), item[1]))

    expected = positions("original.pdf")
    for name in ("native.pdf", "export.pdf"):
        for (c, x, y), (d, u, v) in zip(expected, positions(name), strict=True):
            if c != d or max(abs(x - u), abs(y - v)) > 0.12:
                raise ValueError((name, (c, x, y), (d, u, v)))


def check_heading_with_custom_item(root, tool):
    # amsthm combines the proof's 6pt plus 6pt with the larger fixed
    # theorem topsep. A hand-written first label must not undo that.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""最初の段落。
\begin{proof}最初の証明。\end{proof}
\begin{lemma}[性質]
\begin{enumerate}
\item[(a)] 一番目の項目。
\item[(b)] 二番目の項目。
\end{enumerate}
\end{lemma}
\begin{proof}続く証明。\end{proof}
最後の段落。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0].replace("jsarticle(", 'my proof = newproof "Proof"\njsarticle(') + r"""最初の段落。

\proof:
    最初の証明。

\lemma:
    \theorem_note[性質]

    \enumerate(spacing=0.25, margin=2, around=0.4):
        - \term[(a)] 一番目の項目。

        - \term[(b)] 二番目の項目。

\proof:
    続く証明。

最後の段落。
"""
    _, _, export = typeset(root, tool, yu, tex)
    if r"\item[(a)]" not in export or r"\item[(b)]" not in export:
        raise ValueError(export)


def check_heading_break(root, tool):
    # The first list follows a labelled heading with a rich note. The
    # second follows a proof heading. Both should start below the title.
    tex = HEAD_LIST_TEX.replace(r"\label{min}", r"\label{min}\leavevmode")
    tex = tex.replace("\\begin{lemma}\n", "\\begin{proof}\\leavevmode\n")
    tex = tex.replace("\\end{lemma}\n\\paragraph", "\\end{proof}\n\\paragraph")
    yu = HEAD_LIST_YU.replace("jsarticle(", 'my proof = newproof "Proof"\njsarticle(')
    yu = yu.replace("\\lemma:\n", "\\proof:\n")
    yu = yu.replace("    \\enumerate(", "    \\heading_break()\n\n    \\enumerate(")
    expected, _, export = typeset(root, tool, yu, tex)
    if export.count(r"\leavevmode") != 2:
        raise ValueError(export)
    for heading in (r"\begin{lemma}[最小性と支配]\label{min}", r"\begin{proof}"):
        if heading + "\n  \\leavevmode\n  \\begin{enumerate}" not in export:
            raise ValueError(export)
    run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "export.tex")
    run(root, "dvipdfmx", "-q", "export.dvi")
    got = rows(root, "export.pdf")
    for (p, y, t), (q, z, s) in zip(expected, got, strict=True):
        if p != q or t != s or abs(y-z) > .12:
            raise ValueError((expected, got))


def check_heading_list(root, tool, upright):
    tex, yu = HEAD_LIST_TEX, HEAD_LIST_YU
    # Starred run-in titles have no intervening TOC write before the
    # full-width skip. Check both sides of the punctuation boundary.
    tex = tex.replace(r"\end{document}", r"""\paragraph*{結論．}次の文章。
\subparagraph*{補足，}別の文章。
\end{document}""")
    yu += r"""
\paragraph_title(numbered=false)[結論．]次の文章。

\subparagraph_title(numbered=false)[補足，]別の文章。
"""
    label = r"(\alph*)"
    if upright:
        label = r"\textup{" + label + "}"
        tex = tex.replace(r"(\alph*)", label)
        yu = yu.replace('label="(a)"', 'label="(a)", upright=true')
    rows_tex, _, export = typeset(root, tool, yu, tex)
    if len(rows_tex) != 13 or export.count("label=" + label + ",") != 2:
        raise ValueError((rows_tex, export))
    if r"\begin{lemma}[最小性と支配]\label{min}" not in export:
        raise ValueError(export)
    run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "export.tex")
    run(root, "dvipdfmx", "-q", "export.dvi")

    def positions(pdf):
        source = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        return sorted((float(c.get("y")), float(c.get("x")), c.get("c"))
                      for c in ET.fromstring(source).iter("char")
                      if not c.get("c").isspace() and float(c.get("y")) < 770)

    expected = positions("original.pdf")
    for pdf in ("native.pdf", "export.pdf"):
        actual = positions(pdf)
        if len(actual) != len(expected):
            raise ValueError((pdf, len(expected), len(actual)))
        for (y, x, c), (v, u, d) in zip(expected, actual):
            if c != d or abs(y - v) > 0.03 or abs(x - u) > 0.12:
                raise ValueError((pdf, (x, y, c), (u, v, d)))


def check_item_label_depth(root, tool):
    # When an item starts with a display, only the label contributes
    # depth to the preceding line. The parentheses in (ii) descend
    # below the baseline, while the digits and period in 2. do not.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""条件。
\begin{enumerate}[label=@]
\item First.
\item \[A=\frac{B}{C}\]
\item Last.
\end{enumerate}
結論。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + r"""条件。

\enumerate(label="@", spacing=0.25, margin=2, around=0.4):
    1. First.

    2. \glue(0)

        $$ A = frac(B,C) $$

    3. Last.

結論。
"""
    for label, pattern in ((r"(\roman*)", "(i)"), (r"\arabic*.", "1.")):
        typeset(root, tool, yu.replace("@", pattern), tex.replace("@", label))


def check_display_page(root, tool, height, first):
    # In jsclasses a section's initial null box preserves its flexible
    # skip on a new page. The second display has zero short skip above
    # it, but the first still contributes its flexible skip below.
    tail = "\n\n".join(["第一の条件。", "第二の条件。", "第三の条件。", "最後の条件。", "別の頁。"])
    tex = TEX.replace("@", "0").replace("bottom=25mm", f"height={height}mm")
    tex = tex.replace("BODY", r"""\pagestyle{empty}
\section{高さを調べる}
同じ関係を用いる。
\[x=y\]
\[y=z\]
""" + tail)
    yu = YU.replace("@", "0").replace("width=83,", f'width=83, height={height}, folio="none",')
    yu = yu.replace("BODY", """# 高さを調べる

同じ関係を用いる。

$$ x=y $$

$$ y=z $$

""" + tail)
    a, b, _ = typeset(root, tool, yu, tex)
    if sum(p == 0 for p, _, _ in a) != first or max(abs(y - z) for (_, y, _), (_, z, _) in zip(a, b)) > 0.03:
        raise ValueError((height, a, b))


def check_labelled_break(root, tool):
    # TeX chooses the break after the label's write node. The 8pt
    # topsep and the preceding depth shrink both skips around x=y.
    body = "\n\n".join(["右辺を評価する。", "前の条件。", "別の条件。", "追加の条件。", "最後の条件。"])
    tail = "\n\n".join(["次の段落。", "ほかの段落。", "ここで終わる。"])
    tex = TEX.replace("@", "0").replace("bottom=25mm", "height=46mm")
    tex = tex.replace(r"\begin{document}", r"""\usepackage{amsmath,amsthm}
\newtheorem{lemma}{Lemma}
\begin{document}\pagestyle{empty}""")
    tex = tex.replace("BODY", r"""先にこの等式を使う。
\[x=y\]
""" + body + r"""
\begin{lemma}\label{one}
結論。
\end{lemma}
""" + tail)
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, height=46, folio="none",')
    yu = yu.replace("jsarticle(", 'my lemma = newtheorem("Lemma", "lemma", "document")\njsarticle(')
    yu = yu.replace("BODY", "先にこの等式を使う。\n\n$$ x=y $$\n\n" + body + r"""

\lemma(ref="one"):
    結論。

""" + tail)
    a, _, _ = typeset(root, tool, yu, tex)
    if a[6][0] != 0 or a[7][0] != 1:
        raise ValueError(a)
    check_export_rows(root, a)


def check_rule_page(root, tool):
    height = 53
    # A rule does not consume the preceding below-display skip. The
    # final medskip belongs to the page before the forced break.
    body = "\n\n".join(["第一の条件。", "第二の条件。", "第三の条件。", "第四の条件。", "第五の条件。", "第六の条件。", "最後の条件。"])
    tex = TEX.replace("@", "0").replace("bottom=25mm", f"height={height}mm")
    tex = tex.replace("BODY", r"""\pagestyle{empty}
前提。
\[1=1\]
\par\medskip
\hrule
\medskip
""" + body + r"""
\par\medskip
\newpage
結論。
""")
    yu = YU.replace("@", "0").replace("width=83,", f'width=83, height={height}, folio="none",')
    yu = yu.replace("BODY", r"""前提。

$$ 1=1 $$

\medskip()

\hrule()

\medskip()

""" + body + r"""

\medskip()

\newpage()

結論。
""")
    a, b, _ = typeset(root, tool, yu, tex)
    if [p for p, _, _ in a] != [0] * 9 + [1] or max(
            abs(y - z) for (_, y, _), (_, z, _) in zip(a, b)) > 0.03:
        raise ValueError((a, b))


def check_depth_before_newpage(root, tool):
    # The final line has depth but no explicit skip before \newpage.
    # TeX commits that depth when it inserts the page-filling glue.
    text = [f"第{i}行。" for i in range(1, 9)]
    tex = TEX.replace("@", "0").replace("bottom=25mm", "height=58mm")
    tex = tex.replace("BODY", "\\pagestyle{empty}\n" + "\n\\par\\medskip\n".join(text)
                      + "\n\\newpage\n結論。")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, height=58, folio="none",')
    yu = yu.replace("BODY", "\n\n\\medskip()\n\n".join(text) + "\n\n\\newpage()\n\n結論。")
    a, _, _ = typeset(root, tool, yu, tex)
    if [p for p, _, _ in a] != [0] * 8 + [1]:
        raise ValueError(a)
    check_export_rows(root, a)

    # The implicit \clearpage at the end ships the same lines.
    a, _, _ = typeset(root, tool, yu.split(r"\newpage")[0],
                      tex.split(r"\newpage")[0] + "\\end{document}\n")
    if [p for p, _, _ in a] != [0] * 8:
        raise ValueError(a)


def check_reserved_lines(root, tool):
    # At this height three lines fit after the sixth paragraph. Asking
    # for them after a medskip moves the next paragraph to another sheet.
    body = "\n\n".join(["準備。"] * 6)
    tex = TEX.replace("@", "0").replace("bottom=25mm", "height=51mm")
    tex = tex.replace(r"\begin{document}", "\\usepackage{needspace}\n\\begin{document}")
    tex = tex.replace("BODY", "\\pagestyle{empty}\n" + body + r"""

\medskip
\Needspace{3\baselineskip}
甲。

\newpage
""" + body + r"""

\Needspace{3\baselineskip}
\medskip
乙。
""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, height=51, folio="none",')
    yu = yu.replace("BODY", body + r"""

\medskip()

\need_lines(exact=true, 3)

甲。

\newpage()

""" + body + r"""

\need_lines(exact=true, 3)

\medskip()

乙。
""")
    a, b, _ = typeset(root, tool, yu, tex)
    if [p for p, _, _ in a] != [0] * 6 + [1] + [2] * 7:
        raise ValueError((a, b))


def check_export_rows(root, a):
    run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "export.tex")
    run(root, "dvipdfmx", "-q", "export.dvi")
    b = rows(root, "export.pdf")
    if len(a) != len(b) or any(p != q or abs(y - z) > .12 or s != t
                              for (p, y, s), (q, z, t) in zip(a, b)):
        raise ValueError((a, b))


def check_opening_statement(root, tool):
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""\title{講義}
\author{著者}
\date{}
\maketitle
\begin{lemma}
ここに補題を書く。
\end{lemma}
本文。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + r"""\title: 講義

\author: 著者

\lemma:
    ここに補題を書く。

本文。
"""
    a, _, source = typeset(root, tool, yu, tex)
    if r"\begin{lemma}" not in source:
        raise ValueError(source)
    check_export_rows(root, a)


def check_one_author(root, tool, date, cover=False):
    # jsclasses uses one [t] tabular for an author, including contact
    # details. Its depth forces lineskip to the next line's real ascent.
    tex = TEX.replace("@", "0").replace("BODY", r"""\title{講義}
\author{著者\\大学\\\texttt{a@example.org}}
\date{DATE}
\maketitle
本文。""".replace("DATE", date))
    yu = YU.replace("@", "0").replace("BODY", r"""\title: 講義

\author:
    著者

    大学

    \code("a@example.org")

DATE本文。""".replace("DATE", ("\\date: " + date + "\n\n") if date else ""))
    if cover:
        tex = tex.replace("a4paper]", "a4paper,titlepage]")
        yu = yu.replace("margin=25", "cover=true, margin=25")
    a, _, source = typeset(root, tool, yu, tex)
    if "\\author{著者\\\\\n  大学\\\\\n  \\texttt{a@example.org}}" not in source:
        raise ValueError(source)
    check_export_rows(root, a)
    if "年" in date:
        def date_positions(name):
            xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name)
            return [float(c.get("x")) for c in ET.fromstring(xml).iter("char")
                    if c.get("c") in "年月日"]
        expected = date_positions("original.pdf")
        actual = date_positions("native.pdf")
        if len(expected) != 3 or len(actual) != 3 or any(
                abs(x - y) > .05 for x, y in zip(actual, expected)):
            raise ValueError((date, cover, expected, actual))


def check_typewriter_kern(root, tool):
    # pTeX still has an unpenalized break at the italic correction,
    # just after the penalty for the final Japanese character.
    start = "これから定理を証明するため"
    tex = TEX.replace("@", "0").replace("BODY", start + r"\texttt{reference:examples}で")
    yu = YU.replace("@", "0").replace("BODY", start + r'\typewriter("reference:examples")で')
    a, _, _ = typeset(root, tool, yu, tex)
    if len(a) != 2 or a[-1][2] != "で":
        raise ValueError(a)
    check_export_rows(root, a)


def check_vertical_display(root, tool):
    # amsmath starts a paragraph in vertical mode. A break before that
    # paragraph is legal, and its empty line does not shrink when the
    # short skip is zero. The base LaTeX \[ instead opens a box here.
    tex = TEX.replace("@", "0").replace("bottom=25mm", "height=48.5mm")
    tex = tex.replace(r"\begin{document}", "\\usepackage{amsmath}\n\\begin{document}")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, height=48.5, folio="none",')
    rows = ["先頭。", "一番。", "二番。", "三番。", "最後。"]
    formulas = ["a=b", "b=c", "c=d", "d=e"]
    items = []
    blocks = []
    for text, formula in zip(rows, formulas):
        items.extend([text, r"\[" + formula + r"\]"])
        blocks.extend([text, "$$ " + formula + " $$"])
    tex = tex.replace("BODY", "\\pagestyle{empty}\n" + "\n\n".join(items + rows[-1:]))
    yu = yu.replace("BODY", "\n\n\\new_paragraph()\n\n".join(blocks + rows[-1:]))
    a, _, _ = typeset(root, tool, yu, tex)
    if [s for page, _, s in a if page == 1][0] != "c=d":
        raise ValueError(a)
    check_export_rows(root, a)


def check_align_page(root, tool, height):
    # At 48.5mm only one row fits. At 51.75mm the second baseline
    # fits, but its depth pushes the alignment onto the second page.
    # With 54mm both rows and the introduction fit on the first page.
    tex = TEX.replace("@", "0").replace("bottom=25mm", f"height={height}mm")
    tex = tex.replace(r"\begin{document}", "\\usepackage{amsmath}\n\\begin{document}")
    tex = tex.replace("BODY", r"""\pagestyle{empty}
先頭。

二番。

三番。

四番。

五番。

六番。

さらに，
\begin{align}
x &= 1\label{x}\\
y &= 2\label{y}
\end{align}
本文。""")
    yu = "use std::mark::ams::math::*\n" + YU.replace("@", "0").replace("width=83,", f'width=83, height={height}, equations="document", folio="none",')
    yu = yu.replace("BODY", r"""先頭。

二番。

三番。

四番。

五番。

六番。

さらに，

\align:
    $$:x
        x & =1
    $$

    $$:y
        y & =2
    $$

本文。""")
    a, _, source = typeset(root, tool, yu, tex)
    cut = 9 if height == 54 else 6
    if [p for p, _, _ in a] != [0] * cut + [1] * (10 - cut) or r"\begin{align}" not in source:
        raise ValueError((a, source))
    check_export_rows(root, a)


def check_mixed_number(root, tool):
    # The digit and its inline fractional part form a single number.
    # Only the preceding word may hyphenate on the narrower line.
    head = "次の文献に収められた各章のうち最初に必要"
    tex = TEX.replace("@", "0").replace("BODY", "\n\n".join(
        prefix + r"Chapter~3$\frac12$の例を参照。" for prefix in (head[:-1], head)))
    yu = YU.replace("@", "0").replace("BODY", "\n\n".join(
        prefix + "Chapter\u00a03$ frac(1,2) $の例を参照。" for prefix in (head[:-1], head)))
    a, _, _ = typeset(root, tool, yu, tex)
    if not any(s.endswith("Chap-") for _, _, s in a):
        raise ValueError(a)
    check_export_rows(root, a)


def check_top_float(root, tool, placement, height, page_break=None):
    # jsclasses defers an oversized in-text figure and fills the
    # vacated space with the following text, even inside a paragraph.
    lead = "\n\n".join(f"前の段落{k}。" for k in range(7 if placement == "htbp" else 2))
    tail = "後の文を読む。" * 27
    tex = TEX.replace("@", "0").replace("bottom=25mm", f"height={height}mm")
    tex = tex.replace(r"\begin{document}", "\\usepackage{tikz}\n\\begin{document}\n\\pagestyle{empty}")
    tex = tex.replace("BODY", lead + r"""

\begin{figure}[htbp]\centering
\begin{tikzpicture}
\draw (0,0) -- (4,0);
\draw (0,0) -- (0,2);
\end{tikzpicture}
\caption{直角を挟む辺}
\end{figure}

""" + tail).replace("[htbp]", "[" + placement + "]")
    yu = "use std::mark::sketch::{*, sketch, segment}\n" + YU.replace("@", "0")
    yu = yu.replace("width=83,", f'width=83, height={height}, folio="none",')
    yu = yu.replace("BODY", lead + r"""

\figure_block(place="htbp"):
    \sketch(scale=1):
        \segment((0, 0), (4, 0))

        \segment((0, 0), (0, 2))

    \figcaption(ref="angle"):
        直角を挟む辺

""" + tail).replace('place="htbp"', f'place="{placement}"')
    if page_break:
        tex = tex.replace(tail, "\\" + page_break + "\n\n" + tail)
        yu = yu.replace(tail, "\\" + page_break + "()\n\n" + tail)
    a, _, source = typeset(root, tool, yu, tex)
    if rf"\begin{{figure}}[{placement}]" not in source or r"\label{angle}" not in source:
        raise ValueError(source)
    # At 71mm the box would fit if the page could shrink first. LaTeX
    # tests its natural height, so it crosses five lines. At 72mm it
    # fits below all seven preceding paragraphs. A top-only box comes
    # before both paragraphs on the first page.
    if page_break:
        # \newpage can leave the deferred float at the top of the
        # next text page. \clearpage flushes it on a separate page.
        caption = 0 if height == 72 else 1
        text = 2 if caption and page_break == "clearpage" else 1
        if (a[7][0], a[8][0]) != (caption, text) or "直角" not in a[7][2]:
            raise ValueError(a)
        return
    index = 0 if placement == "t" else 7 if height == 72 else 12
    if a[index][0] != int(index == 12) or "直角" not in a[index][2]:
        raise ValueError(a)
    check_export_rows(root, a)


def check_list_before_proof_box(root, tool):
    # The list closes before amsthm starts a fresh line for the box.
    # Only a list sharing the proof label omits its closing topsep.
    tex = HEAD_LIST_TEX.split(r"\setlist")[0] + r"""\begin{document}
\begin{proof}甲。\begin{enumerate}\item[(1)] 乙。\end{enumerate}\end{proof}
\begin{lemma}丙。\end{lemma}
\begin{proof}\begin{enumerate}\item[(1)] 丁。\end{enumerate}\end{proof}
\begin{lemma}戊。\end{lemma}
\begin{proof}己。\begin{enumerate}[topsep=1em]\item 庚。\end{enumerate}\end{proof}
\begin{lemma}辛。\end{lemma}
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0].replace("jsarticle(", 'my proof = newproof "Proof"\njsarticle(') + r"""
\proof:
    甲。

    \enumerate:
        - \term[(1)] 乙。

\lemma: 丙。

\proof:
    \enumerate:
        - \term[(1)] 丁。

\lemma: 戊。

\proof:
    己。

    \enumerate(around=1):
        1. 庚。

\lemma: 辛。
"""
    typeset(root, tool, yu, tex)


def check_display_after_float(root, tool):
    # The g descender sets prevdepth across the float. A new paragraph
    # inserts an empty line. Otherwise the pre-float line controls the
    # above skip. A tall fraction also needs lineskip rather than baseline glue.
    tex = HEAD_LIST_TEX.split("上の結果")[0]
    yu = "use std::mark::tabular::{*, table, row}\n" + HEAD_LIST_YU.split("上の結果")[0]
    for lead, fresh in [("甲", True), ("甲", False), ("あ" * 27 + "甲", False)]:
        tex += lead + r"""$g$
\begin{table}[ht]\centering
\begin{tabular}{ll}乙 & 丙\end{tabular}
\caption{丁}
\end{table}
"""
        yu += lead + r"""$ g $

\table_block(place="ht"):
    \table[l,l]:
        \row[乙 & 丙]

    \tablecaption:
        丁

"""
        if fresh:
            tex += "\n"
            yu += "\\new_paragraph()\n\n"
        tex += "\\[\\frac{A}{B}\\]\n戊\n\n"
        yu += "$$ frac(A,B) $$\n\n戊\n\n"
    compare_math_anchors(root, tool, yu, tex + "\\end{document}\n", list("甲g乙丙丁AB戊") * 3, .08)


def check_ragged_section(root, tool):
    # The heading exceeds the measure by less than 1pt at natural width.
    # A ragged right margin still permits the spaces to shrink.
    title = "Examples of Simple Operations and Their Applications to Algebra"
    tex = HEAD_LIST_TEX.split("上の結果")[0] + "\\section{" + title + "}\n甲。\n\\end{document}\n"
    yu = HEAD_LIST_YU.split("上の結果")[0] + "# " + title + "\n\n甲。\n"
    typeset(root, tool, yu, tex)


def check_list_ending_in_prose(root, tool):
    # A paragraph after a display is still in the last item. amsthm
    # places the box on a fresh line after closing the list.
    tex = HEAD_LIST_TEX.split(r"\setlist")[0] + r"""\begin{document}
\begin{proof}
\begin{enumerate}
\item[(1)] 計算すると
\[x=y\]
となる。
\end{enumerate}
\end{proof}
次の段落。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0].replace("jsarticle(", 'my proof = newproof "Proof"\njsarticle(') + r"""
\proof:
    \enumerate:
        - \term[(1)] 計算すると

        $$ x=y $$

        となる。

次の段落。
"""
    typeset(root, tool, yu, tex)


def check_js_diagram_caption(root, tool):
    # tikz-cd uses a text baseline for a single row, the matrix centre
    # for several rows. A regular TikZ picture keeps its lower edge.
    for kind in ("two", "one", "sketch"):
        if kind == "sketch":
            picture = r"""\begin{tikzpicture}
\draw (0,0) -- (2,0);
\node[inner sep=0pt] at (0,1) {$A$};
\node[inner sep=0pt] at (2,1) {$B$};
\end{tikzpicture}"""
            body = r"""    \sketch(scale=1.095):
        \segment((0, 0), (2, 0))

        \pin(padding=0,(0, 1))[$ A $]

        \pin(padding=0,(2, 1))[$ B $]"""
        else:
            picture = r"""\begin{tikzcd}[column sep=8em,row sep=6em,cells={nodes={inner sep=.35ex}}]
A \arrow[r] & B""" + (r""" \\
C & D""" if kind == "two" else "") + "\n" + r"\end{tikzcd}"
            body = r"""    \commute(column_gap=8, row_gap=6, padding=0.35, vertical=0.35, em=10.95):
        \object(1, 1)[$ A $]

        \object(1, 2)[$ B $]""" + (r"""

        \object(2, 1)[$ C $]

        \object(2, 2)[$ D $]""" if kind == "two" else "") + r"""

        \edge(1, 2)"""
        tex = r"""\documentclass[uplatex,dvipdfmx,11pt]{jsarticle}
\usepackage{tikz-cd}
\begin{document}
前文。

\begin{figure}[ht]\centering
PICTURE
\caption{説明}
\end{figure}

後文。
\end{document}
""".replace("PICTURE", picture)
        yu = (r"""use std::mark::cd::{*, commute, object, edge}
use std::mark::sketch::{*, sketch, pin, segment}
""" + YU.split("jsarticle(")[0] + r"""jsarticle(size=11, manuscript::get())
...
前文。

\figure_block(place="ht"):
BODY

    \figcaption:
        説明

後文。
""".replace("BODY", body))
        (root / "original.tex").write_text(tex, encoding="utf8")
        (root / "article.yu").write_text(yu, encoding="utf8")
        for name in ("native.pdf", "export.tex"):
            run(root, tool, "article.yu", "-o", name)
        for name in ("original", "export"):
            run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", name + ".tex")
            run(root, "dvipdfmx", "-q", name + ".dvi")
        expected = rows(root, "original.pdf")
        if not any("説明" in line for _, _, line in expected):
            raise ValueError(("missing caption", kind, expected))
        for name in ("native.pdf", "export.pdf"):
            got = rows(root, name)
            if len(expected) != len(got) or any(
                    (a, left) != (b, right) or abs(y1 - y2) > .12
                    for (a, y1, left), (b, y2, right) in zip(expected, got)):
                raise ValueError(("diagram caption", kind, name, expected, got))


def check_mixed_list_hyphenation(root, tool):
    # The item label is boxed, but the words in its body still hyphenate.
    text = "甲" * 19 + "Propositionを参照。"
    tex = TEX.replace("@", "0").replace("BODY", r"\begin{enumerate}\item " + text + r"\end{enumerate}")
    yu = YU.replace("@", "0").replace("BODY", "\\enumerate:\n    1. " + text)
    lines, _, _ = typeset(root, tool, yu, tex)
    if not lines[0][2].endswith("Propo-"):
        raise ValueError(lines)


def check_proof_opening(root, tool):
    # amsthm holds the label until the first paragraph has started.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""甲。
\begin{proof}
\smallskip
\noindent\textbf{乙。}
\[x=1\]
丙。
\end{proof}
丁。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0].replace("jsarticle(", 'my proof = newproof "Proof"\njsarticle(') + r"""甲。

\proof:
    \smallskip()

    \noindent()

    \strong[乙。]

    $$ x=1 $$

    丙。

丁。
"""
    compare_math_anchors(root, tool, yu, tex, list("甲乙丙丁"), .06)


def check_named_proof_list(root, tool):
    # A rich proof title shares the first item's baseline, just like Proof.
    tex = HEAD_LIST_TEX.split(r"\setlist")[0] + r"""\begin{document}
序文。
\begin{proof}[命題1の証明]
\begin{enumerate}
\item[(1)] 甲。
\item[(2)] 乙。
\end{enumerate}
\end{proof}
次の段落。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0].replace("jsarticle(", 'my proof = newproof "Proof"\njsarticle(') + r"""序文。

\proof:
    \proof_title[命題1の証明\chars(".")]

    \enumerate:
        - \term[(1)] 甲。

        - \term[(2)] 乙。

次の段落。
"""
    typeset(root, tool, yu, tex)


def check_missing_reference_width(root, tool):
    # LaTeX typesets ?? in bold when a reference has no destination.
    text = "第4章" + "第@節と" * 3 + "第@節の論文の証明について述べる。"
    tex = TEX.replace("@", "0").replace("BODY", text.replace("@", r"\ref{absent}"))
    yu = YU.replace("@", "0").replace("BODY", text.replace("@", r'\missing("ref","absent")'))
    _, _, exported = typeset(root, tool, yu, tex)
    if exported.count(r"\ref{absent}") != 4:
        raise ValueError(exported)
    # Parentheses around a missing equation number keep the ordinary face.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""甲\eqref{x}乙\pageref{y}丙。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + r"""甲\missing("eqref","x")乙\missing("pageref","y")丙。
"""
    compare_math_anchors(root, tool, yu, tex, list("甲乙丙"), .08)
    # Question marks in a boxed reference do not end an English sentence.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""A \ref{x} Word \eqref{z} End.
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + r"""A \missing("ref","x") Word \missing("eqref","z") End.
"""
    compare_math_anchors(root, tool, yu, tex, list("AWE"), .08)


def check_summary_math_size(root, tool):
    # jsarticle switches to the 9pt design in its abstract. A scaled
    # 10pt formula has narrower letters and moves the next Japanese glyph.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""\begin{abstract}
$(X,d)$を考える。
\end{abstract}
$(Y,t)$とする。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + r"""\abstract(name="概要"):
    $ (X,d) $を考える。

$ (Y,t) $とする。
"""
    compare_math_anchors(root, tool, yu, tex, list("XdをYtと"), .04)


def check_float_table(root, tool):
    tex = TEX.replace("@", "0").replace(r"\begin{document}", "\\usepackage{array}\n\\begin{document}\n\\pagestyle{empty}")
    tex = tex.replace("BODY", r"""参考資料を示す。

\begin{table}[htbp]
\centering\small
\setlength{\tabcolsep}{3pt}
\begin{tabular}{>{\raggedright\arraybackslash}p{0.48\textwidth}>{\raggedright\arraybackslash}p{0.4\textwidth}}
\hline
入力 & Locator\\
\hline
比較 & Definition~3.1; Lemma~2.2; Definitions~3.3,3.8\\
対応 & Proposition~5.8; Lemma~5.12; Proposition~5.13\\
\hline
\end{tabular}
\caption{固定入力}
\end{table}

本文を続ける。""")
    yu = "use std::mark::tabular::{*, table, row}\n" + YU.replace("@", "0")
    yu = yu.replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", r"""参考資料を示す。

\table_block(place="htbp"):
    \body_font(9)

    \table(size=9, padding=3)[l:48%,l:40%]:
        \row(above="line")[入力 & Locator]

        \row(above="line")[比較 & Definition 3.1; Lemma 2.2; Definitions 3.3,3.8]

        \row(below="line")[対応 & Proposition 5.8; Lemma 5.12; Proposition 5.13]

    \tablecaption:
        固定入力

本文を続ける。""")
    a, _, _ = typeset(root, tool, yu, tex)
    check_export_rows(root, a)


def check_flexible_tuple_bars(root, tool):
    # Ordinary bars do not box the medium skips on either side of
    # \cdot. Both are needed to keep the tuple on the first line.
    lead = "甲" * 20
    tex = TEX.replace("@", "2").replace("right=102mm", "width=82mm")
    yu = YU.replace("@", "2").replace("width=83", "width=82")
    tex = tex.replace("BODY", lead + r"$(x,|\cdot|,y)$乙とする。")
    yu = yu.replace("BODY", lead + "$ (x,|dot|,y) $乙とする。")
    compare_math_anchors(root, tool, yu, tex, list("xy乙"), .12)


def check_flexible_radical(root, tool):
    # The sixth and eighth paragraphs need the medium skips beside \cdot.
    # Scripts and the contents of the radical remain independent boxes.
    tex = TEX.replace("@", "0").replace(r"\begin{document}", "\\usepackage{amssymb}\n\\begin{document}\n\\pagestyle{empty}")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    def body(eq):
        return "\n\n".join("例" * k + eq + "の補題Standardによりこの集合に含まれる。"
                           for k in range(3, 15))

    (root / "original.tex").write_text(tex.replace("BODY", body(
        r"$(\mathbb{F}^{n\times k_n},\sqrt{\beta n}\|\cdot\|_F)$")), encoding="utf8")
    (root / "article.yu").write_text(yu.replace("BODY", body(
        "$ fixed((bb(F)^(n times k_n),sqrt(beta n)|| dot ||_F)) $")), encoding="utf8")
    run(root, tool, "article.yu", "-o", "native.pdf")
    run(root, tool, "article.yu", "-o", "export.tex")
    for stem in ("original", "export"):
        run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", stem + ".tex")
        run(root, "dvipdfmx", "-q", stem + ".dvi")

    def marks(name):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name)
        return [(float(ch.get("x")), float(ch.get("y")))
                for ch in ET.fromstring(xml).iter("char") if ch.get("c") == "補"]

    expected = marks("original.pdf")
    for name in ("native.pdf", "export.pdf"):
        actual = marks(name)
        if len(expected) != 12 or any(max(abs(x - u), abs(y - v)) > 0.12
                                     for (x, y), (u, v) in zip(expected, actual, strict=True)):
            raise ValueError((name, expected, actual))



def check_fixed_radical_spacing(root, tool):
    # In fixed parentheses the radical is boxed but the minus still
    # contributes two flexible skips. The long prefix requires a cut
    # inside the formula. A shorter prefix only needs the shrink.
    def body(pair, bracket):
        return "\n\n".join("例" * n + "$ " + formula + " $で得られる値の差を記録しておく。"
                           for n, formula in ((2, pair), (3, bracket), (19, pair), (19, bracket)))

    original = body(r"U_i(\sqrt m\,|p-q|)", r"V_j[\sqrt m\,|p-q|]")
    source = body("U_i fixed((sqrt(m) thin|p-q|))", "V_j fixed([sqrt(m) thin|p-q|])")
    tex = TEX.replace("@", "0").replace("BODY", "\\pagestyle{empty}\n" + original)
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",').replace("BODY", source)
    compare_math_anchors(root, tool, yu, tex, list("pq値") * 4, .12)


def check_inner_jot(root, tool):
    # Two internal gaps. Cover both spellings of a boxed alignment,
    # plus gathered, whose lines have no alignment tab.
    for env, formula in (("aligned", "aligned(x & =a; y & =b; z & =c)"),
                         ("aligned", "x & =a \\\n    y & =b \\\n    z & =c"),
                         ("gathered", "gathered(x=a; y=b; z=c)")):
        lines = r"x&=a\\y&=b\\z&=c" if env == "aligned" else r"x=a\\y=b\\z=c"
        tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""\setlength{\jot}{4.2pt}
甲。
\begin{equation}
\begin{ENV}ROWS\end{ENV}
\end{equation}
乙。
\end{document}
""".replace("ENV", env).replace("ROWS", lines)
        yu = HEAD_LIST_YU.split("上の結果")[0].replace("jsarticle(", "jsarticle(jot=4.2, ")
        yu += "甲。\n\n$$:eq_gap\n    " + formula + "\n$$\n\n乙。\n"
        compare_math_anchors(root, tool, yu, tex, list("甲乙"), .06)


def check_split(root, tool):
    # Only split should force full display skips after a short line.
    # An unsplit first row, an empty left cell and a manual tag all
    # stay inside one display.
    tex = TEX.replace("@", "0").replace(r"\begin{document}", "\\usepackage{amsmath}\n\\begin{document}")
    tex = tex.replace("BODY", r"""\pagestyle{empty}
ここで，
\begin{equation}\label{eq_a}
\begin{split}x&=a\\&=b\end{split}
\end{equation}
同様に，
\begin{equation}\label{eq_b}
\begin{aligned}x&=a\\&=b\end{aligned}
\end{equation}
最後に，
\[\begin{split}y+z\\&=d\end{split}\tag{QM}\]
以上。""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, equations="document", folio="none",')
    yu = yu.replace("BODY", r"""ここで，
$$:eq_a
    split(x & =a; & =b)
$$
同様に，
$$:eq_b
    aligned(x & =a; & =b)
$$
最後に，
$$ split(y+z; & =d) \tag("QM") $$
以上。""")
    a, _, source = typeset(root, tool, yu, tex)
    if (source.count(r"\begin{split}") != 2 or source.count(r"\begin{aligned}") != 1
            or r"\end{split}\label{eq_a}" not in source or r"\end{split}\tag{QM}" not in source):
        raise ValueError(source)
    check_export_rows(root, a)


def check_description_box(root, tool):
    # The label is wider than the hanging margin. Stretching the
    # first body line must not change the width of that label.
    tex = r"""\documentclass[uplatex,dvipdfmx,11pt]{jsarticle}
\begin{document}
甲。
\begin{description}
\item[Test §8; reference, §3; Note, §5.] 丙。BODY
\end{description}
丁。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + r"""甲。

\description:
    - \term[Test §8; reference, §3; Note, §5.] 丙。BODY

丁。
"""
    for text in ("", "長" * 41):
        compare_math_anchors(root, tool, yu.replace("BODY", text), tex.replace("BODY", text),
                             list("甲丙丁"), .06)


def check_item_terms(root, tool):
    tex = TEX.replace("@", "0").replace("BODY", r"""\pagestyle{empty}
先頭。
\begin{enumerate}
\item First.
\item[\textbf{Q.}] Question?
\par\noindent\textbf{A.} Answer.
\item Second.
\end{enumerate}
\begin{itemize}
\item[Case $x$] Case one.
\item Other case.
\end{itemize}
\begin{description}
\item[Term] Meaning.
\end{description}
\subsection*{結び}
続き。""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", r"""先頭。

\enumerate:
    1. First.

    - \term[\strong[Q.]] Question?

    \noindent()

    \strong[A.] Answer.

    2. Second.

\itemize:
    - \term[Case $ x $] Case one.

    - Other case.

\description:
    - \term[Term] Meaning.

\subsection_title[結び]

続き。""")
    a, _, source = typeset(root, tool, yu, tex)
    for mark in [r"\begin{enumerate}", r"\item[\textbf{Q.}] Question?", r"\item Second.",
                 r"\begin{itemize}", r"\item[Case $ x $] Case one.", r"\item[Term] Meaning."]:
        if mark not in source:
            raise ValueError(source)
    check_export_rows(root, a)
    check_item_positions(root)


def check_item_positions(root):
    # Include the protruding label, the first word after the marker,
    # the reset to the ordinary bullet and the following heading.
    def points(pdf):
        data = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        return sorted((letter, float(c.get("y")), float(c.get("x")))
                      for c in ET.fromstring(data).iter("char")
                      if (letter := unicodedata.normalize("NFKC", c.get("c"))) in "12QASMOCx•結続")

    expected = points("original.pdf")
    for name in ("native.pdf", "export.pdf"):
        actual = points(name)
        if len(actual) != len(expected) or len(actual) < 13:
            raise ValueError((name, expected, actual))
        for (c, y, x), (d, v, u) in zip(expected, actual):
            if c != d or abs(y - v) > 0.03 or abs(x - u) > 0.12:
                raise ValueError((name, (c, x, y), (d, u, v)))



def check_mathoff(root, tool, space=""):
    # pTeX offers both a widow penalty and an unpenalized breakpoint
    # at mathoff. Keeping the last character on the first line is
    # possible with shrink, but more expensive than breaking here.
    start = "この条件を満たす任意の二つの実数について和"
    tex = TEX.replace("@", "0").replace("BODY", start + "$x+y$" + space + "が")
    yu = YU.replace("@", "0").replace("BODY", start + "$ x+y $" + space + "が")
    a, _, _ = typeset(root, tool, yu, tex)
    if len(a) != 2 or a[-1][2] != "が":
        raise ValueError(a)
    check_export_rows(root, a)



def check_nocite(root, tool):
    # A register-only paragraph between \backmatter and the bibliography
    # would add two sheets: an empty recto and its blank reverse.
    (root / "refs.bib").write_text(r"""@book{one,author={Jean Example},title={First Book},
publisher={Long Press},year={1986}}
@book{two,author={Ann Example},title={Another Book},
publisher={Example Press},year={1989}}""", encoding="utf8")
    tex = r"""\documentclass[uplatex,dvipdfmx,11pt,a4paper,papersize]{jsbook}
\begin{document}
本文。
\backmatter
\begin{thebibliography}{1}
  \bibitem{one} J.~Example. \newblock \emph{First Book}. \newblock Long Press, 1986.
\end{thebibliography}
\end{document}
"""
    yu = "use std::mark::bibliography::*\n" + YU.split("jsarticle(")[0] + r"""
jsbook(size=11, manuscript::get())
...

本文。

\backmatter()

\nocite("one")

\bibtex("abbrv", "refs.bib")
"""
    a, _, source = typeset(root, tool, yu, tex)
    if a[-1][0] != 2 or r"\bibitem{one}" not in source or r"\bibitem{two}" in source:
        raise ValueError((a, source))
    check_export_rows(root, a)


def check_abbrv_blocks(root, tool):
    # abbrv.bst joins a book's volume to the title, but starts a fresh
    # block at the publisher. A note starts a block of its own.
    (root / "block-refs.bib").write_text(r"""@book{book,author={Jane Example},title={First Book},
volume={2},series={Studies},publisher={Long Press},year={1986}}
@article{paper,author={John Writer},title={A short note},journal={Notes},
year={2001},note={Updated}}""", encoding="utf8")
    tex = TEX.replace("@", "0").replace("BODY", r"""\pagestyle{empty}
本文。
\begin{thebibliography}{1}
  \bibitem{book} J.~Example. \newblock \emph{First Book}, volume~2 of \emph{Studies}.
  \newblock Long Press, 1986.
  \bibitem{paper} J.~Writer. \newblock A short note. \newblock \emph{Notes}, 2001.
  \newblock Updated.
\end{thebibliography}""")
    yu = "use std::mark::bibliography::*\n" + YU.replace("@", "0").replace(
        "width=83,", 'width=83, folio="none",').replace("BODY", r"""本文。

\nocite("*")

\bibtex("abbrv", "block-refs.bib")""")
    original, _, source = typeset(root, tool, yu, tex)
    if source.count(r"\newblock ") != 5 or r"\emph{First Book}, volume~2" not in source:
        raise ValueError(source)
    check_export_rows(root, original)
    # Allow for rounding across the continuous Latin runs. A missing
    # block on the last line would shift its next word by 1.1 bp.
    expected = ptex_positions(root, "original.pdf")
    for pdf in ("native.pdf", "export.pdf"):
        for i, (x, u) in enumerate(zip(expected, ptex_positions(root, pdf), strict=True)):
            if abs(x - u) > .15:
                raise ValueError(("abbrv", pdf, i, x, u))


def check_bibliography_page_break(root, tool):
    # With \bigskip's stretch, cutting before item 2 costs 7030.
    # Splitting its two lines costs 8065 in jsarticle (65 + 4000 + 4000).
    items = ["先行研究。", "文献の書誌情報が二行目に続くときの改ページを調べる。", "別の書誌情報。"]
    lead = "前を確かめる。\n\n\\bigskip\n\n続く段落。\n\n最後の段落。\n\n"
    bib = "\n".join(rf"\bibitem{{k{i}}}{text}" for i, text in enumerate(items, 1))
    tex = TEX.replace("@", "0").replace("bottom=25mm", "height=48.5mm")
    tex = tex.replace("BODY", "\\pagestyle{empty}\n" + lead + "\\begin{thebibliography}{9}\n"
                      + bib + "\n\\end{thebibliography}")
    entries = "\n\n".join(rf'    \bibitem("k{i}", "{i}"){text}' for i, text in enumerate(items, 1))
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, height=48.5, folio="none",')
    yu = yu.replace("BODY", lead.replace("bigskip", "bigskip()")
                    + r'\reference_section(widest="9", "参考文献"):' + "\n" + entries)
    rows, _, _ = typeset(root, tool, yu, tex)
    if [page for page, _, s in rows if s.startswith("[")] != [0, 1, 1]:
        raise ValueError(rows)
    check_export_rows(root, rows)


def check_named_bibliography(root, tool):
    # The sample sets the continuation margin. A label wider than the
    # sample may push the first line further in but must not move the rest.
    sample = "Kirszbraun"
    labels = ("CG-R", "1", "Kirszbraun", "Office AV", "Kirszbraun et al.", "2")
    text = "文献の本文が長く続いて二行目に入る場合にも左端をそろえる。"
    items = [r"\bibitem" + ("" if name.isdecimal() else f"[{name}]") + f"{{k{i}}}{text}"
             for i, name in enumerate(labels)]
    entries = [rf'    \bibitem("k{i}", "{name}"){text}' for i, name in enumerate(labels)]
    tex = TEX.replace("@", "0").replace("BODY", rf"\begin{{thebibliography}}{{{sample}}}" + "\n"
            + "\n".join(items) + "\n\\end{thebibliography}")
    yu = YU.replace("@", "0").replace("BODY", rf'\reference_section(widest="{sample}", "参考文献"):' + "\n"
            + "\n\n".join(entries))
    original, _, exported = typeset(root, tool, yu, tex)
    if rf"\begin{{thebibliography}}{{{sample}}}" not in exported:
        raise ValueError("the named sample changed")

    def positions(doc):
        tree = ET.fromstring(run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", doc))
        return [float(c.get("x")) for c in tree.iter("char") if c.get("c") in "[]文。"]

    check_export_rows(root, original)
    expected = positions("original.pdf")
    for name in ("native.pdf", "export.pdf"):
        actual = positions(name)
        if len(expected) < 4 * len(labels) or any(
                abs(x-y) > 0.12 for x, y in zip(expected, actual, strict=True)):
            raise ValueError((name, expected, actual))


def check_heading_after_display(root, tool):
    # jsclasses puts an empty box on its own baseline before a heading.
    # Exercise both sides of the body baseline skip with two and three rows.
    tex = TEX.replace("@", "0").replace(r"\begin{document}", "\\usepackage{amsmath}\n\\begin{document}")
    tex = tex.replace("BODY", r"""\pagestyle{empty}
導入。
\[\begin{aligned}x&=a\\&=b\end{aligned}\]

\subsection{第一節}
本文。
\[\begin{aligned}x&=a\\&=b\\&=c\end{aligned}\]

\subsection{第二節}
末尾。""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", r"""導入。
$$ aligned(x & =a; & =b) $$

## 第一節

本文。
$$ aligned(x & =a; & =b; & =c) $$

## 第二節

末尾。""")
    a, _, _ = typeset(root, tool, yu, tex)
    check_export_rows(root, a)


def check_display_edge(root, tool):
    # At 10pt, 98 digits and four compact plus signs leave about 5pt
    # on A4. Two more digits extend beyond the paper even after tightening.
    yu = YU.replace("@", "0").replace("width=83,", 'width=160, folio="none",')
    for setting, count, lines in (("", 17, 1), ("", 18, 1), ("", 20, 2),
                                  ('overfull="reflow",', 18, 2),
                                  ('overfull="tex",', 18, 1), ('overfull="tex",', 20, 2)):
        formula = "+".join([c * 20 for c in "1234"] + ["5" * count])
        sample = yu.replace("folio=", setting + ' display_breaks="tex", folio=')
        sample = sample.replace("BODY", "導入。\n\n$$ " + formula + " $$\n\n末尾。")
        (root / "article.yu").write_text(sample, encoding="utf8")
        run(root, tool, "article.yu", "-o", "edge.pdf")
        display = rows(root, "edge.pdf")[1:-1]
        if len(display) != lines or "".join(row[2] for row in display) != formula:
            raise ValueError((setting, count, display))
        if lines == 1:
            data = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", "edge.pdf")
            page = ET.fromstring(data).find("page")
            xs = [float(x) for ch in page.iter("char") if ch.get("c").isdigit()
                  for x in ch.get("quad").split()[::2]]
            shift = 25 * 72 / 25.4 - min(xs)
            margin = float(page.get("width")) - max(xs)
            em = 10 * 72 / 72.27
            if not setting and count == 18:
                if not 0 < shift <= em or abs(margin - em) > .05:
                    raise ValueError((setting, shift, margin))
            elif abs(shift) > .05 or margin <= 0 or (margin < em) != bool(setting):
                raise ValueError((setting, shift, margin))


def check_list_display_edge(root, tool):
    # The description inset stays at 3zw even if a shift would fit another digit.
    yu = YU.replace("@", "0").replace("width=83,", 'width=160, folio="none",')
    for setting, count, lines in (('display_breaks="tex"', 11, 1),
                                  ('display_breaks="tex"', 12, 2),
                                  ('display_breaks="yumark"', 11, 2),
                                  ('display_breaks="tex", overfull="tex"', 13, 1),
                                  ('display_breaks="tex", overfull="tex"', 15, 2)):
        formula = "+".join([c * 20 for c in "1234"] + ["5" * count])
        sample = yu.replace("folio=", setting + ", folio=")
        sample = sample.replace("BODY", r"""\description:
    - \term[項] 導入。

    $$ """ + formula + """ $$

    末尾。""")
        (root / "article.yu").write_text(sample, encoding="utf8")
        run(root, tool, "article.yu", "-o", "list.pdf")
        display = rows(root, "list.pdf")[1:-1]
        if len(display) != lines or "".join(row[2] for row in display) != formula:
            raise ValueError((setting, count, display))
        data = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", "list.pdf")
        page = ET.fromstring(data).find("page")
        xs = [float(x) for ch in page.iter("char") if ch.get("c").isdigit()
              for x in ch.get("quad").split()[::2]]
        margin = float(page.get("width")) - max(xs)
        if abs(min(xs) - 98.50) > .1 or margin < (0 if "overfull" in setting else 10 * 72 / 72.27):
            raise ValueError((setting, count, min(xs), margin))


def check_display_script_glue(root, tool):
    # The three baseline plus signs inside ordinary pairs give up 6 x 4mu.
    # Their neighbors in the subscripts keep their original spacing.
    prefix = "+".join([c * 18 for c in "123"] + ["444444"])
    tex = TEX.replace("@", "0").replace("right=102", "right=25")
    tex = tex.replace("BODY", r"""\pagestyle{empty}
\begin{description}
\item[項] 導入。
\[""" + prefix + r"""+(a_{i+j}+b_{j+k}+c_{k+l})+(1+t^{1/M})\]
末尾。
\end{description}""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=160, display_breaks="tex", folio="none",')
    yu = yu.replace("BODY", r"""\description:
    - \term[項] 導入。

    $$ """ + prefix + """+(a_(i+j)+b_(j+k)+c_(k+l))+(1+t^(1 slash M)) $$

    末尾。""")
    (root / "article.tex").write_text(tex, encoding="utf8")
    (root / "article.yu").write_text(yu, encoding="utf8")
    run(root, "uplatex", "-no-shell-escape", "-interaction=batchmode", "-halt-on-error", "article.tex")
    run(root, "dvipdfmx", "-q", "article.dvi")
    run(root, tool, "article.yu", "-o", "direct.pdf")

    def positions(pdf):
        data = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        return [float(ch.get("x")) for ch in ET.fromstring(data).iter("char") if ch.get("c") in ("+", ")")]

    ref, actual = positions("article.pdf"), positions("direct.pdf")
    if len(ref) != 13 or len(actual) != len(ref) or max(abs(x-y) for x, y in zip(ref, actual)) > .1:
        raise ValueError((ref, actual))


def check_wide_tabular(root, tool):
    # 45 digits plus two 12pt gaps are about 13pt wider than the
    # measure. TeX keeps the three cells on a common baseline.
    tex = TEX.replace("@", "0").replace("BODY", r"""\pagestyle{empty}
導入。
\begin{center}
\begin{tabular}{@{}lll@{}}
111111111111111 & 222222222222222 & 333333333333333\\
4 & 5 & 6\\
\end{tabular}
\end{center}
末尾。""")
    yu = "use std::mark::tabular::{*, table, row}\n" + YU.replace("@", "0")
    yu = yu.replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", r"""導入。

\table(left=0, right=0)[l,l,l]:
    \row[111111111111111 & 222222222222222 & 333333333333333]

    \row[4 & 5 & 6]

末尾。""")
    a, _, _ = typeset(root, tool, yu, tex)
    check_export_rows(root, a)

    def columns(pdf):
        data = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        return {c.get("c"): float(c.get("x")) for c in ET.fromstring(data).iter("char")
                if c.get("c") in "3456"}

    expected = columns("original.pdf")
    for name in ("native.pdf", "export.pdf"):
        xs = columns(name)
        if len(xs) != 4 or any(abs(xs[k] - expected[k]) > .15 for k in "3456"):
            raise ValueError((name, xs, expected))

    # A strict measure and a box too wide even for the paper both call
    # for fitting the table. Neither may put the cells on separate lines.
    tight = yu.replace("width=83,", 'width=83, overfull="reflow",')
    for sample in (tight, yu.replace("222222222222222", "2" * 84)):
        (root / "article.yu").write_text(sample, encoding="utf8")
        run(root, tool, "article.yu", "-o", "fitted.pdf")
        lines = rows(root, "fitted.pdf")
        xs = columns("fitted.pdf")
        if (len(lines) != 4 or lines[2][2] != "456" or
                not xs["4"] < xs["5"] < xs["6"] < xs["3"] <= 108 * 72 / 25.4):
            raise ValueError((lines, xs))


def check_bibliography_gap(root, tool):
    # A wrapping entry keeps the full leading, even in a tightened list.
    labels = ("1", "著者", "2", "3", "4")
    text = "文献の本文が長く続いて二行目に入る場合にも左端をそろえる。"
    items = [r"\bibitem" + ("" if name.isdecimal() else f"[{name}]") + f"{{k{i}}}{text}"
             for i, name in enumerate(labels)]
    entries = [rf'    \bibitem("k{i}", "{name}"){text}' for i, name in enumerate(labels)]
    cases = ((10, "1.0", "itemsep_lines=-0.2", r"-0.2\baselineskip"),
             (10, "1.25", "itemsep_lines=-0.2", r"-0.2\baselineskip"),
             (10, "1.25", "itemsep=1.5", "1.5pt"),
             (11, "1.25", "itemsep=1.5", "1.5pt"))
    for size, stretch, setting, length in cases:
        assignment = rf"\setlength{{\itemsep}}{{{length}}}"
        tex = TEX.replace("@", "0")
        yu = YU.replace("@", "0")
        if size == 11:
            tex = HEAD_LIST_TEX.split("上の結果")[0] + "BODY\n\\end{document}\n"
            yu = HEAD_LIST_YU.split("上の結果")[0] + "BODY\n"
        tex = tex.replace(r"\begin{document}", rf"\linespread{{{stretch}}}\begin{{document}}")
        tex = tex.replace("BODY", r"\begin{thebibliography}{著者}" + "\n" + assignment + "\n"
                          + "\n".join(items) + "\n\\end{thebibliography}")
        yu = yu.replace("jsarticle(", f"jsarticle(stretch={stretch}, ")
        yu = yu.replace("BODY", rf'\reference_section(widest="著者", {setting}, "参考文献"):' + "\n"
                        + "\n\n".join(entries))
        original, _, exported = typeset(root, tool, yu, tex)
        if assignment not in exported:
            raise ValueError((assignment, exported))
        check_export_rows(root, original)


def check_remark_gap(root, tool):
    # amsthm halves topsep both before and after a remark. A neighbouring
    # ordinary theorem keeps the larger skip. The section's null box comes
    # after the end of the trivlist.
    tex = TEX.replace("@", "0").replace(r"\begin{document}", r"""\usepackage{amsthm}
\newtheorem{lemma}{補題}
\theoremstyle{remark}
\newtheorem{remark}[lemma]{注意}
\begin{document}""").replace("BODY", r"""導入。
\begin{remark}[例]最初の注意。\end{remark}
本文。
\begin{lemma}補題の本文。\end{lemma}
\begin{remark}次の注意。\end{remark}
\section*{謝辞}
結び。""")
    yu = YU.replace("@", "0").replace("jsarticle(", r"""my lemma = newtheorem("補題", "lemma", "document")
my remark = newtheorem(style="remark", "注意", "lemma", "document")
jsarticle(""").replace("BODY", r"""導入。

\remark(title="例"):
    最初の注意。

本文。

\lemma:
    補題の本文。

\remark:
    次の注意。

\section_title[謝辞]

結び。""")
    original, _, exported = typeset(root, tool, yu, tex)
    if r"\theoremstyle{remark}" not in exported:
        raise ValueError(exported)
    check_export_rows(root, original)
    # \@upn resets only the shape. Check both the number and the start
    # of the note, where an italic correction would shift the line.
    for name in ("original.pdf", "native.pdf", "export.pdf"):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name)
        fonts = ET.fromstring(xml).iter("font")
        number = next(f.get("name") for f in fonts if any(c.get("c") == "1" for c in f.iter("char")))
        if "Italic" in number or "CMTI" in number:
            raise ValueError((name, number))


def check_statement_hyphens(root, tool):
    # The shorter continuation makes the following display use the short skip.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""\renewcommand{\proofname}{証明}
前の段落。
\begin{proof}
各Hilbert空間におけるtensorを用いたmultiple Wiener integralの具体例
[5, Equation~(2.13)]は
\[
  A+B+C+D+E+F+G+H+I+J+K+L
\]
となる。
\end{proof}
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0].replace("jsarticle(", 'my proof = newproof "証明"\njsarticle(') + r"""前の段落。

\proof:
    各Hilbert空間におけるtensorを用いたmultiple Wiener integralの具体例 [5, Equation (2.13)]は

    $$ A+B+C+D+E+F+G+H+I+J+K+L $$

    となる。
"""
    original, _, exported = typeset(root, tool, yu, tex)
    check_export_rows(root, original)


def check_article_class_grid(root, tool):
    # Test each column on both pages. In twoside mode, size10/11/12.clo
    # truncate the two side margins separately, including negative offsets.
    cases = [
        ("pdflatex", "letterpaper", "", "", 1),
        ("pdflatex", "twoside,12pt,a4paper", 'twoside=true, size=12, stock="a4", ', "", 1),
        ("pdflatex", "twoside,twocolumn,a4paper", 'twoside=true, columns=2, stock="a4", ', "", 2),
        ("pdflatex", "twocolumn,12pt", 'columns=2, size=12, parindent=0, gutter=18, ',
         r"\setlength{\parindent}{0pt}\setlength{\columnsep}{18pt}", 2),
        ("xelatex", "twoside,11pt,a5paper", 'twoside=true, size=11, stock="a5", ', "", 1),
    ]

    def signals(name):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name + ".pdf")
        return [(i, float(ch.get("x")), float(ch.get("y")))
                for i, page in enumerate(ET.fromstring(xml).iter("page"))
                for ch in page.iter("char") if ch.get("c") == "S"]

    for engine, opts, args, extra, columns in cases:
        if not shutil.which(engine):
            continue
        writer = "article"
        if engine == "xelatex":
            writer = "xearticle"
            args += "english=true, "
            extra += r"\usepackage{fontspec}"
        lines = ["Signal here."] * (2 * columns)
        tex = (rf"\documentclass[{opts}]{{article}}" + "\n" + extra + "\n"
               + "\\begin{document}\n" + "\n\\newpage\n".join(lines) + "\n\\end{document}\n")
        yu = (YU.split("jsarticle(")[0] + f"{writer}({args}manuscript::get())\n...\n\n"
              + "\n\n\\newpage()\n\n".join(lines) + "\n")
        (root / "original.tex").write_text(tex, encoding="utf8")
        (root / "article.yu").write_text(yu, encoding="utf8")
        run(root, tool, "article.yu", "-o", "native.pdf")
        run(root, tool, "article.yu", "-o", "export.tex")
        if "{geometry}" in (root / "export.tex").read_text(encoding="utf8"):
            raise ValueError(("class lengths flattened", opts))
        for name in ("original", "export"):
            run(root, engine, "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", name + ".tex")
        ref = signals("original")
        for name in ("native", "export"):
            actual = signals(name)
            if (len(ref) != 2 * columns or len(actual) != len(ref)
                    or any(abs(a - b) > .05 for row, want in zip(actual, ref)
                           for a, b in zip(row, want))):
                raise ValueError((opts, name, ref, actual))


def check_article_floats(root, tool):
    # \@makecaption uses the surrounding font, no strut and a 10pt skip.
    # An empty float has no previous baseline. The text of a nonempty
    # float contributes its depth even when the caption is just one line.
    if not shutil.which("pdflatex"):
        return

    def glyphs(name):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name + ".pdf")
        pages = list(ET.fromstring(xml).iter("page"))
        if len(pages) != 1:
            raise ValueError((name, "split floats", len(pages)))
        return sorted((float(c.get("y")), float(c.get("x")), c.get("c"))
                      for c in pages[0].iter("char") if not c.get("c").isspace())

    for size, place, content, between in [(10, "", False, False), (11, "t", True, True),
                                          (12, "htbp", True, False)]:
        tex = (rf"\documentclass[{size}pt]{{article}}" + "\n"
               + "\\begin{document}\nPrevious words.\n")
        yu = (YU.split("jsarticle(")[0] + f"article(size={size}, manuscript::get())\n"
              + "...\n\nPrevious words.\n\n")
        for env, title, item, label in [("figure", "fig", "Image", "First plot"),
                                        ("table", "table", "Values", "Small sample")]:
            tex += rf"\begin{{{env}}}" + (f"[{place}]" if place else "") + "\\centering\n"
            yu += f"\\{env}_block" + (f'(place="{place}")' if place else "") + ":\n"
            if content:
                tex += item + "\n"
                yu += f"    {item}\n\n"
            tex += rf"\caption{{{label}}}\end{{{env}}}" + "\n"
            yu += f"    \\{title}caption:\n        {label}\n\n"
            if place == "htbp":
                break
            if between and env == "figure":
                tex += "\nTest between.\n"
                yu += "Test between.\n\n"
        (root / "original.tex").write_text(tex + "\\end{document}\n", encoding="utf8")
        (root / "article.yu").write_text(yu, encoding="utf8")
        run(root, tool, "article.yu", "-o", "native.pdf")
        run(root, tool, "article.yu", "-o", "export.tex")
        for name in ("original", "export"):
            run(root, "pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", name + ".tex")
        expected = glyphs("original")
        for name in ("native", "export"):
            actual = glyphs(name)
            if len(expected) != len(actual) or any(
                    c != ch or abs(x - dx) > .05 or abs(y - dy) > .05
                    for (y, x, c), (dy, dx, ch) in zip(expected, actual)):
                raise ValueError((name, size, place, expected, actual))


def check_article_headings(root, tool):
    # A title in the optional argument of \twocolumn occupies one wide
    # box. The abstract below it is an unnumbered, single-column section.
    # The number and the title of each level share a bold Roman font.
    def initials(stem):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", stem + ".pdf")
        return {c.get("c"): (float(c.get("x")), float(c.get("y")))
                for c in ET.fromstring(xml).iter("char") if c.get("c") in "TASXYZ"}

    for engine, size, column, author, space, abstract in (
            ("pdflatex", 10, False, "Writer", 0, True),
            ("pdflatex", 12, False, "Writer", 0, True),
            ("pdflatex", 11, True, "", 0, True),
            ("pdflatex", 12, True, "Writer", 0, True),
            ("xelatex", 10, True, "Writer", 0, True),
            ("pdflatex", 11, False, "Writer", -16, True),
            ("pdflatex", 12, False, "Writer", 8, False)):
        if not shutil.which(engine):
            continue
        opts = ",twocolumn" if column else ""
        fonts = r"\usepackage{fontspec}" if engine == "xelatex" else ""
        # A vspace ends in zero glue. The following list or heading
        # starts with its full space even when the inserted gap is negative.
        tex_gap = rf"\vspace{{{space}bp}}" if space else ""
        yu_gap = rf"\vskip({space}.0)" if space else ""
        tex_summary = r"\begin{abstract}Summary.\end{abstract}" if abstract else ""
        yu_summary = rf"\abstract(column={str(column).lower()}):" + "\n    Summary." if abstract else ""
        tex = rf"""\documentclass[{size}pt{opts}]{{article}}
{fonts}
\title{{Title}}\author{{{author}}}\date{{}}
\begin{{document}}
\maketitle{tex_gap}
{tex_summary}
\section{{Xray}}First.
\subsection{{Yard}}Next.
\subsubsection{{Zero}}Last.
\end{{document}}
"""
        writer = "xearticle" if fonts else "article"
        by = r"\author: " + author if author else ""
        yu = YU.split("jsarticle(")[0] + rf"""{writer}(size={size}, columns={2 if column else 1}, english=true, manuscript::get())
...
\title: Title

{by}

{yu_gap}

{yu_summary}

# Xray

First.

## Yard

Next.

### Zero

Last.
"""
        (root / "original.tex").write_text(tex, encoding="utf8")
        (root / "article.yu").write_text(yu, encoding="utf8")
        run(root, tool, "article.yu", "-o", "native.pdf")
        run(root, tool, "article.yu", "-o", "export.tex")
        for stem in ("original", "export"):
            run(root, engine, "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", stem + ".tex")
        ref = initials("original")
        for name in ("native", "export"):
            actual = initials(name)
            if (len(ref) != (6 if abstract else 4) or actual.keys() != ref.keys()
                    or any(abs(x - y) > .05 for k in ref for x, y in zip(ref[k], actual[k]))):
                raise ValueError((engine, size, column, space, name, ref, actual))


def check_article_wrapping(root, tool):
    # The first title fits on one line only with interword shrink. Subsequent
    # titles have a hanging indent equal to the number and a bold quad.
    if not shutil.which("pdflatex"):
        return
    parts = (
        (1, "Samples and the stability of nearby disjoint sets in the plane", "First"),
        (2, "A long title containing many words about transformations of the plane "
            "and their local properties under composition", "Second"),
        (3, "A detailed description of examples and counterexamples in the applications "
            "of elementary geometric estimates", "Third"),
        (1, "Comparison of several natural notions of distance between closed sets and "
            "the limits of sequences in the plane", "Last"),
    )

    def rows(stem):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", stem + ".pdf")
        lines = {}
        for c in ET.fromstring(xml).iter("char"):
            if not c.get("c").isspace():
                lines.setdefault(float(c.get("y")), []).append((float(c.get("x")), c.get("c")))
        return [("".join(c for _, c in line), line[0][0], y, line[-1][0])
                for y, line in sorted(lines.items()) if y < 750]

    # Moving the margins in by 1 mm makes microtype compress the text
    # of the first heading. The number stays at the nominal left edge.
    for margin, fonts, options, items, count in (
            (25, "", "", parts, 11),
            (26, r"\usepackage[T1]{fontenc}\usepackage{lmodern,microtype}",
             "lmodern=true, microtype=true, ", parts[:1], 2)):
        tex = (r"\documentclass[a4paper,11pt]{article}" "\n"
               rf"\usepackage[margin={margin}mm]{{geometry}}" "\n"
               + fonts + "\n" + r"\begin{document}" + "\n")
        yu = (YU.split("jsarticle(")[0] +
              f'article(stock="a4", size=11, margin={margin}, {options}manuscript::get())\n...\n')
        for level, title, label in items:
            tex += "\\" + "sub" * (level - 1) + "section{" + title + "}\n" + label + " line.\n"
            yu += "\n" + "#" * level + f" {title}\n\n{label} line.\n"
        (root / "original.tex").write_text(tex + "\\end{document}\n", encoding="utf8")
        (root / "paper.yu").write_text(yu, encoding="utf8")
        run(root, tool, "paper.yu", "-o", "native.pdf")
        run(root, tool, "paper.yu", "-o", "export.tex")
        for stem in ("original", "export"):
            run(root, "pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", stem + ".tex")
        ref = rows("original")
        for stem in ("native", "export"):
            actual = rows(stem)
            if (len(ref) != count or len(actual) != len(ref)
                    or any(a != b or abs(x - u) > .05 or abs(y - v) > .05 or abs(r - s) > .4
                           for (a, x, y, r), (b, u, v, s) in zip(ref, actual))):
                raise ValueError((stem, ref, actual))


def check_article_sizes(root, tool):
    if (not shutil.which("xelatex") or not shutil.which("kpsewhich")
            or subprocess.run(["kpsewhich", "xeCJK.sty"], stdout=subprocess.DEVNULL).returncode):
        return
    paragraphs = "Alpha text.\n\nBeta text.\n\nGamma text.\n\n"
    samples = (("small", 9), ("footnotesize", 8), ("normalsize", 10), ("large", 12))
    for size, spread in ((10, "1.22"), (11, "1.0"), (12, "1.0")):
        tex = (rf"\documentclass[{size}pt,a4paper]{{article}}" + "\n"
               + r"\usepackage[margin=25mm]{geometry}" + "\n"
               + rf"\linespread{{{spread}}}\begin{{document}}" + "\n"
               + "".join("\\" + cmd + "\n" + paragraphs for cmd, _ in samples)
               + "\\end{document}\n")
        yu = YU.split("jsarticle(")[0] + rf"""xearticle(stock="a4", size={size}, stretch={spread}, margin=25, english=true, manuscript::get())
...

""" + "".join(rf"\body_font(parskip=0, {n})" + "\n\n" + paragraphs for _, n in samples)
        (root / "article.yu").write_text(yu, encoding="utf8")
        (root / "original.tex").write_text(tex, encoding="utf8")
        run(root, tool, "article.yu", "-o", "native.pdf")
        run(root, tool, "article.yu", "-o", "export.tex")
        for stem in ("original", "export"):
            run(root, "xelatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", stem + ".tex")

        def pitches(name):
            lines = [y for _, y, s in rows(root, name) if s.endswith("text.")]
            if len(lines) != 3 * len(samples):
                raise ValueError((name, lines))
            return [lines[i] - lines[i - 1] for i in range(1, len(lines)) if i % 3]

        expected = pitches("original.pdf")
        for name in ("native.pdf", "export.pdf"):
            actual = pitches(name)
            if any(abs(x - y) > .02 for x, y in zip(actual, expected)):
                raise ValueError((size, spread, name, expected, actual))


def check_article_title_shrink(root, tool):
    # With no paragraph glue, only the closing center in \maketitle
    # can shrink enough to fit the second line on this short page.
    if not shutil.which("xelatex"):
        return
    tex = r"""\documentclass[11pt,a4paper]{article}
\usepackage[left=25mm,right=25mm,top=25mm,textheight=57mm]{geometry}
\usepackage{fontspec}
\setlength{\parskip}{0pt}
\title{Simple title}
\author{A. Author}
\date{April 20}
\begin{document}
\maketitle
First.

Second.

Third.

Fourth.
\end{document}
"""
    yu = YU.split("jsarticle(")[0] + r"""xearticle(size=11, stock="a4", margin=25, height=57, parskip=0, english=true, manuscript::get())
...

\title: Simple title

\author: A. Author

\date: April 20

First.

Second.

Third.

Fourth.
"""
    (root / "article.yu").write_text(yu, encoding="utf8")
    (root / "original.tex").write_text(tex, encoding="utf8")
    run(root, tool, "article.yu", "-o", "native.pdf")
    run(root, "xelatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "original.tex")

    def signals(stem):
        return [(p, y, s) for p, y, s in rows(root, stem + ".pdf")
                if s in ("First.", "Second.", "Third.", "Fourth.")]

    a, b = signals("original"), signals("native")
    if ([p for p, _, _ in a] != [0, 0, 1, 1] or len(b) != 4
            or any(p != q or abs(y - z) > .05 or s != t
                   for (p, y, s), (q, z, t) in zip(a, b))):
        raise ValueError((a, b))


def check_article_front(root, tool):
    # A date closes at normalsize even though its glyphs are large.
    # With no date the author's tabular strut can touch the abstract.
    for size, par, spread, date, family in (
            (10, 3.5, 1.22, "2026年10月19日", "ja"),
            (11, 8, 1, "", "ja"),
            (12, 3.5, 1.22, "April 20", "cm"),
            (10, 3.5, 1.22, "April 20", "xe"),
            (11, 8, 1, "", "xe")):
        jp = family == "ja"
        engine = "pdflatex" if family == "cm" else "xelatex"
        if not shutil.which(engine):
            continue
        if jp and (not shutil.which("kpsewhich") or subprocess.run(
                ["kpsewhich", "xeCJK.sty"], stdout=subprocess.DEVNULL).returncode):
            continue
        name = "概要" if jp else "Abstract"
        fonts = (r"\usepackage{xeCJK}" "\n"
                 r"\setCJKmainfont[BoldFont=HaranoAjiGothic-Medium.otf]{HaranoAjiMincho-Regular.otf}"
                 if jp else r"\usepackage{fontspec}" if family == "xe" else "")
        tex = rf"""\documentclass[{size}pt,a4paper]{{article}}
\usepackage[margin=23mm]{{geometry}}
{fonts}
\renewcommand{{\abstractname}}{{{name}}}
\setlength{{\parskip}}{{{par}pt}}
\linespread{{{spread}}}
\title{{Simple title}}
\author{{A. Author}}
\date{{{date}}}
\begin{{document}}
\maketitle
\begin{{abstract}}First line.\end{{abstract}}
Body.
\end{{document}}
"""
        writer = "article" if family == "cm" else "xearticle"
        when = r"\date: " + date if date else ""
        yu = YU.split("jsarticle(")[0] + rf"""{writer}(size={size}, stock="a4", margin=23, parskip={par}, stretch={spread}, english=true, manuscript::get())
...

\title: Simple title

\author: A. Author

{when}

\abstract(name="{name}"):
    First line.

Body.
"""
        (root / "article.yu").write_text(yu, encoding="utf8")
        (root / "original.tex").write_text(tex, encoding="utf8")
        run(root, tool, "article.yu", "-o", "native.pdf")
        run(root, tool, "article.yu", "-o", "export.tex")
        output = (root / "export.tex").read_text(encoding="utf8")
        if not output.startswith("% !TeX program = " + engine + "\n"):
            raise ValueError(output[:600])
        if family == "xe" and (r"\usepackage{fontspec}" not in output or any(
                s in output for s in ("{xeCJK}", "{inputenc}", "{fontenc}", "{lmodern}", r"\yuHeadingFont"))):
            raise ValueError(output[:600])
        for stem in ("original", "export"):
            run(root, engine, "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", stem + ".tex")

        def baselines(filename):
            return [(y, s) for _, y, s in rows(root, filename) if y < 500]

        expected = baselines("original.pdf")
        for filename in ("native.pdf", "export.pdf"):
            actual = baselines(filename)
            if (len(expected) != 5 + bool(date) or len(actual) != len(expected)
                    or any(t != s or abs(x - y) > .02 for (x, t), (y, s) in zip(expected, actual))):
                raise ValueError((size, filename, expected, actual))


def check_contents_name(root, tool):
    def check(options, title):
        source = YU.split("jsarticle(")[0] + r"""xearticle(stock="a4", size=11, margin=23, english=true, manuscript::get())
...

\body_font(parskip=0, 9)

\contents(""" + options + r""")()

\body_font(10)

\newpage()

# Intro

## First

First text.

## Second

Second text.

## Third

Third text.
"""
        (root / "article.yu").write_text(source, encoding="utf8")
        run(root, tool, "article.yu", "-o", "native.pdf")
        run(root, tool, "article.yu", "-o", "export.tex")
        out = (root / "export.tex").read_text(encoding="utf8")
        if title != "Contents":
            local = "\\begingroup\n\\renewcommand{\\contentsname}{" + title + "}\n\\tableofcontents\n\\endgroup"
            if local not in out or r"\renewcommand{\figurename}" in out:
                raise ValueError(out)
        elif "contentsname" in out:
            raise ValueError(out)
        docs = ["native.pdf"]
        if (shutil.which("xelatex") and shutil.which("kpsewhich")
                and subprocess.run(["kpsewhich", "xeCJK.sty"], stdout=subprocess.DEVNULL).returncode == 0):
            for _ in range(2):
                run(root, "xelatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "export.tex")
            docs.append("export.pdf")
        for doc in docs:
            entries = [(y, text) for page, y, text in rows(root, doc) if page == 0]
            if not entries or entries[0][1] != title.replace(" ", ""):
                raise ValueError((doc, entries))
            y = [y for y, s in entries if any(word in s for word in ("First", "Second", "Third"))]
            if len(y) != 3 or any(abs(b - a - 12 * 72 / 72.27) > .02 for a, b in zip(y, y[1:])):
                raise ValueError((doc, entries))
    check('name="目次", depth=3', "目次")
    check('name="Topic index"', "Topic index")
    check('depth=3', "Contents")


def check_formula_gaps(root, tool):
    # All four displays have their own row separator and an optional
    # length. A cases strut takes 1.2 times the local baseline. The
    # other three use an independent 3pt jot, even with linespread.
    def distances(pdf, expected):
        positions = {s: y for page, y, s in rows(root, pdf) if page == 0}
        pairs = [("ax>0", "bx≤0"), ("c=1", "d=2"), ("e=3", "=4"), ("g", "h")]
        for (top, bottom), points in zip(pairs, expected):
            actual = positions[bottom] - positions[top]
            if abs(actual - points * 72 / 72.27) > .055:
                raise ValueError((pdf, top, bottom, actual, points, positions))

    for size, stretch, em, leading in [(10, 1.22, 10, 12), (11, 1, 10.95, 13.6), (12, 1, 12, 14.5)]:
        source = YU.split("jsarticle(")[0] + (
            f'xearticle(stock="a4", size={size}, stretch={stretch:.2f}, margin=23, english=true, manuscript::get())'
        ) + r"""
...

場合分けと行列。

$$ cases(a & x>0, rowgap(0.4em), b & x<=0) $$

$$ aligned(c & =1; rowgap(-2); d & =2) $$

$$ split(e & =3; rowgap(1mm); & =4) $$

$$ gathered(g; rowgap(3); h) $$
"""
        (root / "article.yu").write_text(source, encoding="utf8")
        pitch = leading * stretch
        expected = [pitch * 1.2 + em * .4, pitch + 1, pitch + 3 + 72.27 / 25.4, pitch + 6]
        run(root, tool, "article.yu", "-o", "native.pdf")
        distances("native.pdf", expected)
        run(root, tool, "article.yu", "-o", "export.tex")
        if size == 10:
            run(root, tool, "article.yu", "-o", "article.html")
        if (shutil.which("xelatex") and shutil.which("kpsewhich")
                and subprocess.run(["kpsewhich", "xeCJK.sty"], stdout=subprocess.DEVNULL).returncode == 0):
            run(root, "xelatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "export.tex")
            distances("export.pdf", expected)


def check_article_proof(root, tool):
    if not shutil.which("xelatex"):
        return
    src = YU.split("jsarticle(")[0] + r"""my proof = newproof "Proof"
my local_style = theorem_style(mark=".", above=0.6, below=0.6, "local")
my lemma = local_style("Lemma", "lemma", "section")

xearticle(size=10, stock="a4", margin=23, parskip=3.5, stretch=1.22, english=true, manuscript::get())
...

First.

\lemma:
    Before.

\proof:
    First proof.

\lemma:
    Middle.

\proof:
    Second proof.

After.

\proof:
    Third proof.

\proof:
    Fourth proof.

Last.
"""
    for size in (10,11,12):
        (root / "article.yu").write_text(src.replace("size=10", f"size={size}"), encoding="utf8")
        run(root, tool, "article.yu", "-o", "native.pdf")
        run(root, tool, "article.yu", "-o", "export.tex")
        run(root, "xelatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "export.tex")
        def markers(doc):
            return [(text, y) for page, y, text in rows(root, doc)
                    if page == 0 and any(word in text for word in ("Lemma", "Proof", "First", "Last", "After"))]
        native, tex = markers("native.pdf"), markers("export.pdf")
        if len(native) != 9 or [s for s, y in native] != [s for s, y in tex]:
            raise ValueError((size, native, tex))
        # The theorem's 0.6em uses the selected face's quad. In 12pt
        # pdfLaTeX the T1 Latin Modern quad differs from the XeTeX face.
        if any(abs(a - b) > .2 for (_, a), (_, b) in zip(native, tex)):
            raise ValueError((size, native, tex))


def check_article_display_tag(root, tool):
    if not shutil.which("pdflatex"):
        return
    # A long tag shifts the display left into the preceding line's
    # predisplay size. Its top and bottom skips must both be normal.
    tex = r"""\documentclass[10pt,a4paper]{article}
\usepackage[left=25mm,top=25mm,textwidth=83mm]{geometry}
\usepackage{amsmath}
\pagestyle{empty}
\setlength{\parindent}{0pt}
\setlength{\parskip}{3.5pt}
\begin{document}
Let
\[
12345678901234567890123456789012\tag{Result}
\]
After.
\[
x=y
\]

Next.
\end{document}
"""
    yu = YU.split("jsarticle(")[0] + r"""use std::mark::ams::math::*
article(stock="a4", margin=25, width=83, parindent=0, parskip=3.5, english=true, folio="none", manuscript::get())
...
Let

$$ 12345678901234567890123456789012 \tag("Result") $$

After.

$$ x=y $$

\new_paragraph()

Next.
"""
    (root / "original.tex").write_text(tex, encoding="utf8")
    (root / "article.yu").write_text(yu, encoding="utf8")
    run(root, tool, "article.yu", "-o", "native.pdf")
    run(root, tool, "article.yu", "-o", "export.tex")
    for name in ("original", "export"):
        run(root, "pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", name + ".tex")

    def positions(name):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name + ".pdf")
        return {ch.get("c"): (float(ch.get("x")), float(ch.get("y")))
                for ch in ET.fromstring(xml).iter("char") if ch.get("c") in "L0RAN"}

    ref = positions("original")
    if len(ref) != 5:
        raise ValueError(ref)
    for name in ("native", "export"):
        actual = positions(name)
        if actual.keys() != ref.keys() or any(abs(u - v) > .1 for k in ref
                                              for u, v in zip(actual[k], ref[k])):
            raise ValueError((name, ref, actual))


def check_article_flush(root, tool):
    if not shutil.which("pdflatex"):
        return
    # Ordinary text before a trivlist does not trigger \partopsep.
    # The internal paragraph has no extra list gap of its own.
    original = r"""\documentclass[11pt]{article}
\usepackage[margin=1in]{geometry}
\pagestyle{empty}
\begin{document}
Opening.
\begin{flushright}First\\Second

Next\end{flushright}
Between.
\begin{flushleft}Left\\Last\end{flushleft}
Closing.
\end{document}
"""
    manuscript = YU.split("jsarticle(")[0] + r"""article(size=11, margin=25.4, folio="none", manuscript::get())
...

Opening.

\flushright:
    First\newline()Second

    Next

\noindent()

Between.

\flushleft:
    Left\newline()Last

\noindent()

Closing.
"""
    (root / "original.tex").write_text(original, encoding="utf8")
    (root / "article.yu").write_text(manuscript, encoding="utf8")
    run(root, tool, "article.yu", "-o", "native.pdf")
    run(root, tool, "article.yu", "-o", "export.tex")
    for name in ("original", "export"):
        run(root, "pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", name + ".tex")
    for name in ("native", "export"):
        expected, actual = [rows(root, f + ".pdf") for f in ("original", name)]
        if (len(expected) != 8 or len(actual) != 8
                or any(t != s or abs(y - z) > .1
                       for (_, y, t), (_, z, s) in zip(expected, actual))):
            raise ValueError((name, expected, actual))
        left, right = [ptex_positions(root, f + ".pdf") for f in ("original", name)]
        if len(left) != len(right) or any(abs(x - y) > .1 for x, y in zip(left, right)):
            raise ValueError((name, left, right))


def check_js_centered_title(root, tool):
    # The centered title has infinite stretch on both margins. A
    # second katakana pair would force the first line to shrink.
    name = "mm-spaceのpyramid上の距離の比較と図形上のセパレーションの例"
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""\title{TITLE}
\author{A. Reader}
\date{}
\maketitle
本文。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + r"""\title: TITLE

\author: A. Reader

本文。
"""
    a, b, _ = typeset(root, tool, yu.replace("TITLE", name), tex.replace("TITLE", name))
    if not a[0][-1].endswith("セパ") or not a[1][-1].startswith("レーション"):
        raise ValueError((a, b))
    check_export_rows(root, a)


def check_js_title_note_before_abstract(root, tool):
    # A title footnote separates the title's final skip from the opening
    # center of the abstract in jsclasses. Latin-only authors still have
    # tabular padding and the stretchable space around \and.
    original = r"""\documentclass[uplatex,dvipdfmx,11pt]{jsarticle}
\title{見本の題\thanks{和文Nと英字X}}
\author{A. Example\thanks{〒123 \texttt{example}} \and B. Writer\thanks{Another note.}}
\date{}
\begin{document}
\maketitle
\begin{abstract}
概要の本文
\end{abstract}
本文の行
\end{document}
"""
    manuscript = HEAD_LIST_YU.split("上の結果")[0] + r"""\title: 見本の題\thanks[和文Nと英字X]

\authors:
    \author: A. Example\thanks[〒123 \typewriter("example")]

    \author: B. Writer\thanks[Another note.]

\abstract(name="概要"):
    概要の本文

本文の行
"""
    (root / "original.tex").write_text(original, encoding="utf8")
    (root / "article.yu").write_text(manuscript, encoding="utf8")
    run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "original.tex")
    run(root, "dvipdfmx", "-q", "original.dvi")
    run(root, tool, "article.yu", "-o", "native.pdf")
    tex, yu = rows(root, "original.pdf"), rows(root, "native.pdf")
    for text in ("概要の本文", "本文の行"):
        a, b = [[y for page, y, s in lines if page == 0 and s == text] for lines in (tex, yu)]
        if len(a) != 1 or len(b) != 1 or abs(a[0] - b[0]) > 0.12:
            raise ValueError((tex, yu))

    def marks(pdf):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        return sorted((c.get("c"), float(c.get("y")), float(c.get("x")), float(font.get("size")))
                      for font in ET.fromstring(xml).iter("font") for c in font.iter("char")
                      if c.get("c") in "∗†‡NX123" and float(c.get("y")) < 770)

    expected, actual = marks("original.pdf"), marks("native.pdf")
    if (len(expected) != 11 or len(expected) != len(actual)
            or any(a[0] != b[0] or max(abs(x - y) for x, y in zip(a[1:], b[1:])) > .12
                   for a, b in zip(expected, actual))):
        raise ValueError((expected, actual))


def check_title_note_breaks(root, tool):
    # The second line starts at the text margin in article, at the
    # hanging indent in jsarticle. Both use the footnote baseline skip.
    def marks(pdf):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        return sorted((c.get("c"), float(c.get("y")), float(c.get("x")), float(font.get("size")))
                      for font in ET.fromstring(xml).iter("font") for c in font.iter("char")
                      if c.get("c") in "∗XYZ所連")

    for cls, size in [("jsarticle", 11), ("article", 10), ("article", 11), ("article", 12)]:
        js = cls == "jsarticle"
        if not js and not shutil.which("pdflatex"):
            continue
        options = ("uplatex,dvipdfmx," if js else "") + f"{size}pt"
        first, second = ("所属", "連絡先") if js else ("X institute", "Y contact")
        tex = rf"""\documentclass[{options}]{{{cls}}}
\title{{Sample}}
\author{{Alice\thanks{{{first}\\{second}: \texttt{{Z}}}} \and John}}
\date{{}}
\begin{{document}}
\maketitle
Body.
\end{{document}}
"""
        yu = YU.split("jsarticle(")[0] + rf"""{cls}(size={size}, manuscript::get())
...

\title: Sample

\authors:
    \author: Alice\thanks[{first}\newline(){second}: \typewriter("Z")]

    \author: John

Body.
"""
        (root / "original.tex").write_text(tex, encoding="utf8")
        (root / "article.yu").write_text(yu, encoding="utf8")
        run(root, "uplatex" if js else "pdflatex", "-no-shell-escape",
            "-halt-on-error", "-interaction=batchmode", "original.tex")
        if js:
            run(root, "dvipdfmx", "-q", "original.dvi")
        run(root, tool, "article.yu", "-o", "native.pdf")
        expected, actual = marks("original.pdf"), marks("native.pdf")
        if (len(expected) != 5 or len(actual) != len(expected)
                or any(a[0] != b[0] or max(abs(x-y) for x, y in zip(a[1:], b[1:])) > .12
                       for a, b in zip(expected, actual))):
            raise ValueError((cls, size, expected, actual))


def check_article_title_and_optics(root, tool):
    if not shutil.which("pdflatex"):
        return
    tex = r"""\documentclass[letterpaper,11pt]{article}
\usepackage[margin=25mm]{geometry}
\usepackage[T1]{fontenc}
\usepackage{lmodern,microtype}
\title{A short title\\\large First continuation\\Second continuation}
\author{A. Writer}
\date{Autumn}
\begin{document}
\maketitle
One.
\end{document}"""
    yu = YU.split("jsarticle(")[0] + r"""article(size=11, margin=25, lmodern=true, microtype=true, manuscript::get())

...

\title: A short title

\subtitle: First continuation

\subtitle: Second continuation

\author: A. Writer

\date: Autumn

One.
"""
    (root / "original.tex").write_text(tex)
    (root / "article.yu").write_text(yu)
    run(root, tool, "article.yu", "-o", "native.pdf")
    run(root, tool, "article.yu", "-o", "export.tex")
    result = (root / "export.tex").read_text()
    if (result.count(r"\usepackage{microtype}") != 1 or
            r"\title{A short title\\\large First continuation" not in result or
            r"\author{A. Writer}" not in result):
        raise ValueError(result[:1800])
    for name in ("original", "export"):
        run(root, "pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", name + ".tex")
    expected = rows(root, "original.pdf")
    for pdf in ("native.pdf", "export.pdf"):
        actual = rows(root, pdf)
        for (p, y, s), (q, z, t) in zip(expected[:5], actual[:5], strict=True):
            if p != q or s != t or abs(y-z) > .05:
                raise ValueError((pdf, expected, actual))


def check_article_fonts(root, tool):
    if not shutil.which("pdflatex"):
        return
    body = r"""
...

Café. The same text in an ordinary article.

Before

$$ integral_a^b f(x) d x $$

After

$$ cases(a & x>0, rowgap(0.4em), b & x<=0) $$

Last
"""
    for size in (10, 11, 12):
        for modern in (False, True):
            font = "lmodern=true, " if modern else ""
            call = f'article(size={size}, margin=25, {font}manuscript::get())'
            source = YU.split("jsarticle(")[0] + call + body
            (root / "article.yu").write_text(source, encoding="utf8")
            run(root, tool, "article.yu", "-o", "native.pdf")
            run(root, tool, "article.yu", "-o", "export.tex")
            tex = (root / "export.tex").read_text()
            if (r"\usepackage{lmodern}" in tex) != modern or "xeCJK" in tex:
                raise ValueError((size, modern, tex[:430]))
            run(root, "pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "export.tex")
            if (rf"\documentclass[letterpaper,{size}pt]{{article}}" not in tex
                    or r"\usepackage[margin=25mm]{geometry}" not in tex
                    or r"\emergencystretch=0em" not in tex):
                raise ValueError((size, modern, tex[:1600]))
            # Compare the integration limits and the following case rows.
            # A scaled lmex10 would make the display over 4pt too high at
            # 12pt. Using the nominal body size for em adds another .1pt.
            def positions(doc):
                return {s: y for page, y, s in rows(root, doc) if page == 0}
            direct, latex = positions("native.pdf"), positions("export.pdf")
            for mark in ("Before", "b", "a", "After", "ax>0", "bx≤0", "Last"):
                if abs(direct[mark] - latex[mark]) > .055:
                    raise ValueError((size, modern, mark, direct, latex))


# uplatex uses strokes, the native renderer fills thin rectangles.
# Measure the four edges of each piece of ink in PDF points.
def rule_boxes(root, pdf):
    data = run(root, "mutool", "draw", "-q", "-F", "trace", "-o", "-", pdf)
    boxes = []
    for p in ET.fromstring(data).iter():
        if p.tag not in ("stroke_path", "fill_path"):
            continue
        a, b, c, d, e, f = map(float, p.get("transform").split())
        xy = [(float(pt.get("x")), float(pt.get("y"))) for pt in p
              if pt.tag in ("moveto", "lineto")]
        xs, ys = zip(*[(a*x+c*y+e, b*x+d*y+f) for x, y in xy])
        half = float(p.get("linewidth", 0)) / 2
        dx = half if min(xs) == max(xs) else 0
        dy = half if min(ys) == max(ys) else 0
        boxes.append((min(xs)-dx, min(ys)-dy, max(xs)+dx, max(ys)+dy))
    return boxes


def check_column_spans(root, tool):
    # The middle rule is suppressed for exactly one row, and each
    # subsequent entry must use its physical column in the preamble.
    tex = TEX.replace("@", "0").replace(r"\begin{document}", "\\usepackage{array}\n\\begin{document}\n\\pagestyle{empty}")
    tex = tex.replace("BODY", r"""本文。

\begin{center}
\begin{tabular}{|p{40pt}|p{50pt}|p{60pt}|}
\hline
A & B & C\\\hline
\multicolumn{2}{|l|}{Left} & \raggedleft D\tabularnewline\hline
E & \multicolumn{2}{r|}{Right}\\\hline
\multicolumn{3}{|c|}{Center}\\\hline
F & G & H\\\hline
\end{tabular}
\end{center}

終わり。""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", r"""本文。

\table(grid=true)[|40pt|,50pt|,60pt|]:
    \row(above="line")[A & B & C]

    \cells(above="line"):
        \multicolumn(2, "left")

        Left

        \aligned_cell("right")

        D

    \cells(above="line"):
        \cell()

        E

        \multicolumn(2, "right")

        Right

    \cells(above="line"):
        \multicolumn(3, "center")

        Center

    \row(above="line", below="line")[F & G & H]

終わり。""")
    a, _, result = typeset(root, tool, yu, tex)
    for part in [r"\multicolumn{2}{|l|}{Left}", r"\multicolumn{2}{r|}{Right}",
                 r"\multicolumn{3}{|c|}{Center}", r"\raggedleft D \tabularnewline"]:
        if part not in result:
            raise ValueError((part, result[-800:]))
    check_export_rows(root, a)

    ref = rule_boxes(root, "original.pdf")
    if len(ref) != 6 + 4 + 3 + 3 + 2 + 4:
        raise ValueError(ref)
    for pdf in ("native.pdf", "export.pdf"):
        actual = rule_boxes(root, pdf)
        for want in ref:
            def delta(got):
                return max(abs(x - y) for x, y in zip(got, want))
            best = min(actual, key=delta)
            if delta(best) > .03:
                raise ValueError((pdf, want, best, delta(best)))
            actual.remove(best)
        if actual:
            raise ValueError((pdf, actual))


def check_plain_tag_depth(root, tool):
    # The second display is tall enough to expose the depth of the
    # preceding tag. Only the last numbered line has parentheses.
    tex = TEX.replace("@", "0").replace(
        r"\begin{document}", "\\usepackage{amsmath}\n\\begin{document}\n\\pagestyle{empty}")
    tex = tex.replace("BODY", r"""式。
\begin{equation*}1=1\tag*{特例A}\end{equation*}
\[\frac{1}{2}\]
\begin{equation*}2=2\tag{通常B}\end{equation*}
\[\frac{3}{4}\]
以上。""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", r"""式。
$$ 1=1 \tag_plain("特例A") $$
$$ frac(1,2) $$
$$ 2=2 \tag("通常B") $$
$$ frac(3,4) $$
以上。""")
    expected, _, _ = typeset(root, tool, yu, tex)
    check_export_rows(root, expected)


def check_fixed_jot(root, tool):
    # With nomag* the font grows, but the 3pt amsmath jot does not.
    tex = TEX.replace("@", "0").replace("10pt,a4paper", "11pt,nomag*,a4paper")
    tex = tex.replace(r"\begin{document}", "\\usepackage{amsmath}\n\\begin{document}\n\\pagestyle{empty}")
    tex = tex.replace("BODY", r"""始め。
\[\begin{aligned}1&=2 \\ &=3\end{aligned}\]
終わり。""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, size=11, magnify=false, fixed=true, folio="none",')
    yu = yu.replace("BODY", r"""始め。
$$ aligned(1 & =2; & =3) $$
終わり。""")
    expected, _, _ = typeset(root, tool, yu, tex)
    check_export_rows(root, expected)


def check_single_tag(root, tool):
    # TeX moves the number to its own baseline if the entire formula
    # fits but the number does not. The below-display skip disappears.
    tex = TEX.replace("@", "0").replace(r"\begin{document}", "\\usepackage{amsmath}\n\\begin{document}\n\\pagestyle{empty}")
    tex = tex.replace("BODY", r"""式。
\begin{equation}\label{eq_long}
123456789012345678901234567890123456789012345
\end{equation}
次の行。
\begin{equation}\label{eq_mid}
1234567890123456789012345678901234567890
\end{equation}
以上。""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, equations="document", folio="none",')
    yu = yu.replace("BODY", r"""式。
$$:eq_long
    123456789012345678901234567890123456789012345
$$
次の行。
$$:eq_mid
    1234567890123456789012345678901234567890
$$
以上。""")
    a, _, result = typeset(root, tool, yu, tex)
    check_export_rows(root, a)


def check_list_tag(root, tool):
    # With a 3zw description inset, the two longer rows require
    # a separate number. Check the shifted and centered cases as well.
    tex = TEX.replace("@", "0").replace(r"\begin{document}", "\\usepackage{amsmath}\n\\begin{document}\n\\pagestyle{empty}")
    tex = tex.replace("BODY", r"""\begin{description}
\item[項] 導入。
\begin{equation}
DIGITS
\end{equation}
次の行。
\end{description}""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, equations="document", folio="none",')
    yu = yu.replace("BODY", r"""\description:
    - \term[項] 導入。

    $$:test
        DIGITS
    $$

    次の行。""")

    def positions(pdf):
        text = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        return sorted(float(c.get("x")) for c in ET.fromstring(text).iter("char") if c.get("c") == "1")

    for n in (41, 38, 32, 24):
        digits = "1" * n
        a, _, _ = typeset(root, tool, yu.replace("DIGITS", digits), tex.replace("DIGITS", digits))
        check_export_rows(root, a)
        x, y = positions("original.pdf"), positions("native.pdf")
        if len(x) != n + 1 or len(y) != len(x) or any(abs(i - j) > .12 for i, j in zip(x, y)):
            raise ValueError((n, x, y))


def check_js_formula_text(root, tool):
    tex = TEX.replace("@", "0").replace(r"\begin{document}", "\\usepackage{amsmath}\n\\begin{document}\n\\pagestyle{empty}")
    tex = tex.replace("BODY", r"""本文。
\[
\frac{d}{3(1+x)}\text{-neighborhood}
\]
次の行。
\[
\text{open set}\qquad\text{開集合}
\]
\[
x\text{ の閉包}\qquad\text{条件 の下で }y
\]
\emph{例 $\text{(2)}\Rightarrow\text{(1)}$} の判定。$\text{(2)}$ の値。

以上。""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", r"""本文。
$$ frac(d,3(1+x))"-neighborhood" $$
次の行。
$$ "open set" wide "開集合" $$
$$ x" の閉包" wide "条件 の下で "y $$
\emph[例 $ "(2)" => "(1)" $] の判定。$ "(2)" $ の値。

以上。""")
    a, _, result = typeset(root, tool, yu, tex)
    check_export_rows(root, a)
    def origins(pdf):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        return [(c.get("c"), float(c.get("x"))) for c in ET.fromstring(xml).iter("char")
                if c.get("c") in "nht開合の閉包条件下で判値()"]
    ref = origins("original.pdf")
    for doc in ("native.pdf", "export.pdf"):
        actual = origins(doc)
        if len(actual) != len(ref) or any(a != b or abs(x-y) > .1
                                         for (a, x), (b, y) in zip(ref, actual)):
            raise ValueError((doc, ref, actual))


def check_longtable_depth(root, tool):
    # The null box in the next \@startsection sees the depth of the
    # previous heading, of the last header row, or zero after a rule.
    tex = TEX.replace("@", "0").replace(
        r"\begin{document}", "\\usepackage{longtable,booktabs}\n\\begin{document}\n\\pagestyle{empty}")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    source = r"初めの段落。"
    body = source
    for heading, separator, options, rule in [
        ("見出しなし", "", "", ""),
        ("繰り返し", r"\endhead", ", repeat=1", ""),
        ("罫線付き", r"\midrule\endhead", ", repeat=1", '(below="mid")'),
    ]:
        source += (rf"\subsection*{{{heading}}}" + "\n"
                   + "\\begin{longtable}{@{}ll@{}}\n"
                   + r"番号 & 種類\\" + separator + "\n"
                   + r"一 & 定理\\" + "\n\\end{longtable}\n")
        body += (f"\n\n\\subsection_title[{heading}]\n\n"
                 + rf'\table(centered=false, left=0, right=0, long="c"{options})[l,l]:' + "\n"
                 + rf"    \row{rule}[番号 & 種類]" + "\n\n"
                 + r"    \row[一 & 定理]")
    source += r"\subsection*{続き}本文。"
    body += "\n\n\\subsection_title[続き]\n\n本文。"
    expected, _, _ = typeset(root, tool, yu.replace("BODY", body), tex.replace("BODY", source))
    check_export_rows(root, expected)


def check_spanning_header(root, tool):
    # The caption shares the table's enlarged strut, followed by the
    # caption font's own baseline. Ragged columns can leave room at
    # the right without having to split a hyphenated name.
    tex = TEX.replace("@", "0").replace(r"\begin{document}", "\\usepackage{longtable,array}\n\\begin{document}\n\\pagestyle{empty}")
    tex = tex.replace("BODY", r"""本文。
\par\small
\renewcommand{\arraystretch}{1.12}
\begin{longtable}{|l|>{\raggedright\arraybackslash}p{110pt}|}
\caption{実験}\\
\hline A & B\\\hline\endfirsthead
\hline A & B\\\hline\endhead
\multicolumn{2}{|l|}{Example}\\\hline
F & Sample item root tree qm-space data.\\\hline
\end{longtable}""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", r"""本文。

\body_font(9)

\longcaption:
    実験

\table(size=9, centered=false, stretch=1.12, grid=true, long="c", repeat=1)[|l,|l:110pt|]:
    \row(above="line", below="line")[A & B]

    \cells:
        \multicolumn(2, "left")

        Example

    \row(above="line", below="line")[F & Sample item root tree qm-space data.]""")
    a, _, result = typeset(root, tool, yu, tex)
    if result.count("A & B") != 2 or r"\multicolumn{2}{|l|}{Example}" not in result:
        raise ValueError(result[-850:])
    check_export_rows(root, a)


def check_rule_before_heading(root, tool):
    # The rule resets prevdepth. A following heading may stay on this
    # page or break after the rule and its closing medskip.
    for height in (90, 50.2):
        tex = TEX.replace("@", "0").replace("bottom=25mm", f"height={height}mm")
        tex = tex.replace("BODY", r"""\pagestyle{empty}
一行目。\par 二行目。\par 三行目。\par 四行目。
\par 五行目。\par 六行目。\par 七行目。\par 八行目。
\par\medskip\hrule\medskip
\subsection*{次の項目}
最後の行。""")
        yu = YU.replace("@", "0").replace("width=83,", f'width=83, height={height}, folio="none",')
        yu = yu.replace("BODY", r"""一行目。

二行目。

三行目。

四行目。

五行目。

六行目。

七行目。

八行目。

\medskip()

\hrule()

\medskip()

\subsection_title[次の項目]

最後の行。""")
        a, _, _ = typeset(root, tool, yu, tex)
        if len(a) != 10 or a[7][0] != 0 or a[8][0] != int(height < 60):
            raise ValueError(a)
        check_export_rows(root, a)


def check_named_skip_before_theorem(root, tool):
    # The trivlist penalty follows the skip and the previous depth.
    # The break before the skip has no penalty.
    height = 93.3
    tex = TEX.replace("@", "0").replace("bottom=25mm", f"height={height}mm")
    tex = tex.replace(r"\begin{document}", r"""\usepackage{amsmath,amsthm}
\newtheorem{lemma}{Lemma}
\begin{document}\pagestyle{empty}""")
    yu = YU.replace("@", "0").replace("width=83,", f'width=83, height={height}, folio="none",')
    yu = yu.replace("jsarticle(", 'my lemma = newtheorem("Lemma", "lemma", "document")\njsarticle(')
    tail = "後の条件。\n\n" * 4
    tex = tex.replace("BODY", r"条件。\[x=y\]" * 6 + r"""
最後の行。\par\smallskip
\begin{lemma}\label{one}結論。\[x=y\]
証明する。\end{lemma}
""" + tail)
    yu = yu.replace("BODY", "条件。\n\n$$ x=y $$\n\n" * 6 + r"""最後の行。

\smallskip()

\lemma(ref="one"):
    結論。

    $$ x=y $$

    証明する。

""" + tail)
    a, _, _ = typeset(root, tool, yu, tex)
    if a[12][0] != 0 or a[13][0] != 1:
        raise ValueError(a)


def check_named_skip_before_heading(root, tool):
    # The section penalty follows \bigskip. At that breakpoint TeX
    # counts both the glue and the depth of the last body line.
    text = [f"第{i}行。" for i in range(1, 8)]
    end = "\n\n".join([f"例{i}。" for i in range(1, 7)])
    height = 80.5
    tex = TEX.replace("@", "0").replace("bottom=25mm", f"height={height}mm")
    tex = tex.replace(r"\begin{document}", "\\begin{document}\n\\pagestyle{empty}")
    tex = tex.replace("BODY", "\n\n".join(s + r"\par\bigskip" for s in text)
                      + "\n\n\\subsection*{実例}\n\n" + end)
    yu = YU.replace("@", "0").replace("width=83,", f'width=83, height={height}, folio="none",')
    yu = yu.replace("BODY", "\n\n".join(s + "\n\n\\bigskip()" for s in text)
                    + "\n\n\\subsection_title[実例]\n\n" + end)
    a, _, _ = typeset(root, tool, yu, tex)
    check_export_rows(root, a)


def check_inference_rules(root, tool):
    head = YU.split("jsarticle(")[0]
    # The first label belongs to the first rule. Its width must not
    # displace the next rule. An axiom has no bar.
    examples = [
        (25.4, r"""
Before.

$$ infer(premises(Gamma, x lr(:) tau; (tau, K)), R_(emptyset.alt), "Var") wide infer(A, B, "Lam") $$

Middle.

$$ infer(P, R) $$

Sets $A in emptyset$ and $B in emptyset.alt$.

$$ emptyset quad emptyset.alt quad X_(emptyset.alt) quad Y_(a_(emptyset.alt)) $$

$$ infer(premises(P; Q), R_(emptyset.alt), "Tuple") $$

After.

$$ infer("", A, "Ax") $$

End.
""", [r"\Gamma, x {:} \tau \\ (\tau, K)", r"\inferrule*[Right=Var]",
      r"\qquad \inferrule*[Right=Lam]", r"\inferrule*{P}{R}", r"\inferrule*[Right=Ax]{}{A}",
      r"\emptyset \quad \varnothing \quad X_{\varnothing}", r"Y_{a_{\varnothing}}"],
         ["VarLam", "Tuple", "AAx", "End."], 4),
        (72, r"""
Start.

$$ infer(premises(x_1+y_1=a; x_2+y_2=b; x_3+y_3=c; x_4+y_4=d), a+b+c+d, "Sum") $$

Next.

$$ infer(premises(P; Q), R, "Var") wide infer(A, B, "Lam") $$

End.
""", [r"\inferrule*[Right=Sum]", r"x_{3} + y_{3} = c \\ x_{4} + y_{4} = d"],
         ["1122", "3344", "Sum", "Next.", "VarLam", "End."], 3),
    ]
    for width, body, fragments, marks, count in examples:
        call = (f'article(stock="a4", size=11, horizontal={width}, vertical=25, '
                'lmodern=true, manuscript::get())')
        (root / "article.yu").write_text(head + call + "\n...\n" + body, encoding="utf8")
        run(root, tool, "article.yu", "-o", "export.tex")
        run(root, tool, "article.yu", "-o", "native.pdf")
        tex = (root / "export.tex").read_text()
        for part in [r"\usepackage{mathpartir}", r"\begin{mathpar}", *fragments]:
            if part not in tex:
                raise ValueError((part, tex[-1200:]))
        actual = rule_boxes(root, "native.pdf")
        native = rows(root, "native.pdf")
        if len(actual) != count or any(m not in [s for _, _, s in native] for m in marks):
            raise ValueError((width, actual, native))
        if (not shutil.which("pdflatex") or not shutil.which("kpsewhich")
                or subprocess.run(["kpsewhich", "mathpartir.sty"], capture_output=True).returncode):
            continue
        run(root, "pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "export.tex")
        exported = rule_boxes(root, "export.pdf")
        if len(exported) != count:
            raise ValueError(exported)
        for expect, got in zip(sorted(exported), sorted(actual)):
            if max(abs(x-y) for x, y in zip(expect, got)) > .13:
                raise ValueError((width, expect, got))
        ref = rows(root, "export.pdf")
        for mark in marks:
            ys = [[y for _, y, s in data if s == mark] for data in (native, ref)]
            if any(len(a) != 1 for a in ys) or abs(ys[0][0] - ys[1][0]) > .13:
                raise ValueError((width, mark, ys))


def check_cramped_scripts(root, tool):
    # In the denominator a pair of scripts can need extra clearance.
    # TeX then raises the pair until the superscript clears .8 x-height.
    # It may lift the subscript higher than its original baseline.
    tex = TEX.replace("@", "0").replace(
        r"\begin{document}", r"\usepackage{amsmath}\begin{document}\pagestyle{empty}")
    tex = tex.replace("BODY", r"""本文。
\[
\frac{f(q)^p}{f_p^p}
\]
次の行。
\[
\frac{a}{b_i^p}+\frac{a}{b_1^2}
\]
以上。""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", r"""本文。
$$ frac(f(q)^p,f_p^p) $$
次の行。
$$ frac(a,b_i^p)+frac(a,b_1^2) $$
以上。""")
    original, _, _ = typeset(root, tool, yu, tex)
    check_export_rows(root, original)


def check_centered_minipage(root, tool):
    tex = TEX.replace("@", "0").replace("BODY", r"""前の段落。
\begin{center}
\fbox{\begin{minipage}{0.91\textwidth}
\textbf{主張。}本文の幅に対して箱の内側の幅を決める。長い文は枠の内側で自然に折り返す。

続きの段落。
\end{minipage}}
\end{center}
次の段落。""")
    yu = YU.replace("@", "0").replace("BODY", r"""前の段落。

\minipage(width=0.91, frame=true):
    \strong[主張。]本文の幅に対して箱の内側の幅を決める。長い文は枠の内側で自然に折り返す。

    続きの段落。

次の段落。""")
    original, _, exported = typeset(root, tool, yu, tex)
    if r"\fbox{\begin{minipage}{0.91\linewidth}" not in exported:
        raise ValueError(exported)
    check_export_rows(root, original)


def check_minipage_caption(root, tool):
    tex = TEX.replace("@", "0").replace(
        r"\begin{document}", r"\usepackage{tikz}\begin{document}\pagestyle{empty}")
    tex = tex.replace("BODY", r"""\noindent\begin{minipage}{0.4\linewidth}
左側
\end{minipage}\hfill%
\begin{minipage}{0.5\linewidth}\centering
\begin{tikzpicture}
\draw (0,0)--(1,2);
\end{tikzpicture}\\
{\color{blue}\small 図は $a$．\\説明の続き．}
\end{minipage}

次の段落。""")
    yu = ("use std::mark::sketch::{*, sketch, segment}\n"
          + YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",'))
    yu = yu.replace("BODY", r"""\my left_pane:
    左側

\minipages(widths=(0.4, 0.5), align = "center", left_pane):
    \center:
        \sketch:
            \segment((0, 0), (1, 2))

        \textcolor(0,0,255)[\small[図は $ a $．]]

        \textcolor(0,0,255)[\small[説明の続き．]]

次の段落。""")
    original, _, exported = typeset(root, tool, yu, tex)
    if exported.count(r"\begin{center}") != 1:
        raise ValueError(exported)
    check_export_rows(root, original)


def ptex_positions(root, pdf, ascii_only=False):
    doc = ET.fromstring(run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf))
    return [float(c.get("x")) for c in doc.iter("char") if not c.get("c").isspace()
            and (not ascii_only or unicodedata.normalize("NFKC", c.get("c")).isascii())]


def ptex_companion_text(doc):
    chars = (c.get("c") for face in doc.iter("font") if face.get("name") == "FuzukueSymbols-Regular"
             for c in face.iter("char") if not c.get("c").isspace())
    return unicodedata.normalize("NFKC", "".join(chars))


def check_cm_math_outlines(root, tool):
    # The two radicals use different symbol widths within a single line.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""例 $x^{\sqrt a}X\quad x^{y^{\sqrt b}}Y$ 終。
\end{document}"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + "例 $ x^(sqrt(a)) X quad x^(y^(sqrt(b))) Y $ 終。\n"
    compare_math_anchors(root, tool, yu, tex, list("aXbY終"), .06)
    # The small family reaches cmr10 for the fraction. The matrix
    # restarts the extension family at cmex7, even on a magnified page.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""例 $x^{\left(\frac{a}{b}\right)}X\quad x^{\left(\begin{matrix}a\\b\\c\end{matrix}\right)+z}Y$ 終。
\end{document}"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + "例 $ x^(lr((frac(a,b)))) X quad x^(lr((matrix(a;b;c)))+z) Y $ 終。\n"
    compare_math_anchors(root, tool, yu, tex, list("Xc+zY終"), .06)
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""例 $x^{\sqrt{\frac{a}{b}}}X\quad x^{\sqrt{a^2}}Y$ 終。
\end{document}"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + "例 $ x^(sqrt(frac(a,b))) X quad x^(sqrt(a^2)) Y $ 終。\n"
    compare_math_anchors(root, tool, yu, tex, list("XY終"), .06)
    # amsmath measures explicit sizes in a fresh text-style box.
    # The enclosed letter stays in the surrounding script style.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""例 $x^{\Big|a\Big|}+y_{\Bigl\|b\Bigr\|}+z^{\biggl(c\biggr)}=Q$ 終。
\end{document}"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + (
        "例 $ x^(Big(bar) a Big(bar))+y_(Big(norm) b Big(norm))"
        "+z^(bigg(paren.l) c bigg(paren.r))=Q $ 終。\n")
    compare_math_anchors(root, tool, yu, tex, list("abcQ終"), .06)
    if not os.environ.get("TEX_SYMBOLS"):
        return

    # With the companion installed, the same Unicode string must be
    # selectable even when the font and the design size change.
    for header, template in [
            ("amsart", yu.split("use std::mark::*")[0] + "use std::mark::ams::article::*\n"),
            ("jsarticle", yu.split("my lemma")[0]),
            ("article", yu.split("my lemma")[0])]:
        for latin in (False, True):
            options = "lmodern=true, " if latin else ""
            source = (template + header + "(" + options + "manuscript::get())\n...\n\n"
                      + "Let $ x_(i_j)+2=Y $.\n")
            (root / "article.yu").write_text(source, encoding="utf8")
            run(root, tool, "article.yu", "-o", "native.pdf")
            doc = ET.fromstring(run(root, "mutool", "draw", "-q", "-F", "stext",
                                    "-o", "-", "native.pdf"))
            math = ptex_companion_text(doc)
            text = unicodedata.normalize("NFKC", "".join(c.get("c") for c in doc.iter("char")))
            if math != ("" if latin else "xij+2=Y") or "xij+2=Y" not in "".join(text.split()):
                raise ValueError((header, latin, math, text))


def check_ptex_article(root, tool):
    # In article.cls, 11pt changes the Mincho em but not the format's
    # kanjiskip or xkanjiskip. The first line only fits with that shrink.
    body = ("日本語で書いた本文の文字の大きさを比べる。漢字とひらがなが続くと、"
            "全角一字の幅の差が少しずつ積み重なる。同じ用紙に同じ余白を取ったとき、"
            "一行に何文字が入るかを確かめる。\n\n例A終\n\n原稿の revision 12 では記号Aを使う。"
            "\n\n集合Ωの上のσ代数を考える。")
    tex = r"""\documentclass[11pt,a4paper,dvipdfmx]{article}
\usepackage[margin=25mm]{geometry}
\pagestyle{empty}
\begin{document}
BODY
\end{document}
"""
    yu = YU.split("jsarticle(")[0] + r"""article(stock="a4", size=11, margin=25, japanese="ptex", folio="none", manuscript::get())
...
BODY
"""
    original, _, exported = typeset(root, tool, yu.replace("BODY", body), tex.replace("BODY", body))
    if (not exported.startswith("% !TeX program = uplatex\n")
            or "集合Ωの上のσ代数" not in exported
            or r"\usepackage{pxjahyper}" not in exported or r"\pagestyle{empty}" not in exported):
        raise ValueError(exported)
    check_export_rows(root, original)

    # A one-unit TJ correction moves a glyph by about 0.01 bp. A loose
    # line-break tolerance would miss both a wrong initial indent and
    # the accumulated difference between CM and LM character widths.
    expected = ptex_positions(root, "original.pdf")
    for pdf in ("native.pdf", "export.pdf"):
        for i, (x, u) in enumerate(zip(expected, ptex_positions(root, pdf), strict=True)):
            if abs(x - u) > 0.001:
                raise ValueError((pdf, i, x, u))
    if os.environ.get("TEX_SYMBOLS"):
        # The companion supplies OT1 outlines. The selectable text must
        # keep the source letters and spaces, including the gap before 12.
        doc = ET.fromstring(run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", "native.pdf"))
        roman = ptex_companion_text(doc)
        text = "".join(c.get("c") for c in doc.iter("char"))
        if roman != "Arevision12A" or " revision 12 " not in text:
            raise ValueError((roman, text))


PTEX_TEX = r"""\documentclass[@pt,a4paper,dvipdfmx]{article}
\usepackage[margin=25mm]{geometry}
\usepackage{amsmath}
\pagestyle{empty}
\begin{document}
"""
PTEX_YU = YU.split("jsarticle(")[0] + r"""article(stock="a4", size=@, margin=25, japanese="ptex", folio="none", manuscript::get())
...
"""


def check_ptex_contents(root, tool):
    # Entry 25 can fit at the foot of page one. With article.cls's
    # stretchable skips and section penalty, TeX instead starts page two
    # there, keeping the section with the subsection that follows it.
    tex = PTEX_TEX.replace("@", "11") + r"""\setlength{\parskip}{2.7375pt}
\tableofcontents
\newpage
"""
    yu = PTEX_YU.replace("@", "11").replace("margin=25", "margin=25, parskip=2.7375") + r"""
\contents(depth=3)()

\newpage()

"""
    for i in range(28):
        command, heading = ("subsection", "##") if i in (2, 4, 26) else ("section", "#")
        tex += f"\\{command}{{Entry {i:02}}}\nText.\n"
        yu += f"{heading} Entry {i:02}\n\nText.\n\n"
    tex += "\\end{document}\n"
    # The first pass creates original.toc, the second accounts for its
    # second page, and typeset reads the updated page numbers.
    (root / "original.tex").write_text(tex, encoding="utf8")
    for _ in range(2):
        run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "original.tex")
    expected, _, _ = typeset(root, tool, yu, tex)
    page_two = [s for page, _, s in expected if page == 1]
    if not page_two or "Entry25" not in page_two[0]:
        raise ValueError(page_two)


def check_wrapped_contents(root, tool):
    # The section title hyphenates in the contents. Its continuation
    # starts under the title, while the page number stays flush right.
    title = ("A short survey of useful examples in functional analysis "
             "and basic noncommutative geometry")
    tex = PTEX_TEX.replace("@", "11") + r"""\tableofcontents
\newpage
\section{TITLE}
Text.
\end{document}
""".replace("TITLE", title)
    yu = PTEX_YU.replace("@", "11") + r"""
\contents(depth=3)()

\newpage()

# TITLE

Text.
""".replace("TITLE", title)
    (root / "original.tex").write_text(tex, encoding="utf8")
    run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "original.tex")
    expected, _, _ = typeset(root, tool, yu, tex)
    lines = [s for page, _, s in expected if page == 0]
    if len(lines) != 3 or not lines[-2].endswith("noncom-") or lines[-1] != "mutativegeometry2":
        raise ValueError(lines)

    def positions(pdf):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf, "1")
        return [float(c.get("x")) for c in ET.fromstring(xml).iter("char") if c.get("c").isalnum()]

    for x, u in zip(positions("original.pdf"), positions("native.pdf"), strict=True):
        if abs(x - u) > .5:
            raise ValueError((x, u))


def check_ptex_mixed(root, tool):
    # In a formula, blanks are Roman while Japanese runs use the class
    # zw. Both inside and between runs the pTeX skip stays at 2.40555pt.
    tex = PTEX_TEX.replace("@", "11") + r"""
Start
\[A\text{ 甲 } B\text{ 乙丙丁戊己庚辛壬癸}\]
\[C\text{山D川}E\,\text{森}\,F\]
\end{document}
"""
    yu = PTEX_YU.replace("@", "11") + r"""
Start

$$ A " 甲 " B " 乙丙丁戊己庚辛壬癸" $$

$$ C "山D川" E thin "森" thin F $$
"""
    compare_math_anchors(root, tool, yu, tex, list("A甲B乙丙丁戊己庚辛壬癸C山D川E森F"), .06)

    # A change of font must carry the DVI pen's rounding error. Brackets
    # and stops also exercise explicit glue among implicit kanjiskips.
    mixed = ("和文AとBの間に数式$x$が来る。括弧（英字ABC）や、直後に文字を置いた例「日本語」"
             "などを含める。次の一文でも英小文字abcと記号$C$の位置を調べる。")
    # A one-sp change to the measure affects all five Japanese gaps
    # before alpha at 12pt. At 10pt the space before revision is critical.
    latin = ("変数の名前を alpha とする。英字ABCと日本語の境界に加えて、数字1234を含む文を"
             "同じ段落に並べる。原稿の revision 12 では記号Aの後にも説明を加えた。")
    fences = ("文字の並びを「見本」と呼ぶ。その直後の（補足）を読み、項目「番号」と項目「日付」を"
              "確認する。括弧（特に丸括弧）の前後の位置と、次の行の先頭を記録する。")
    stops = ("読点、句点。読点、句点。別の組合せ，句点．さらに別の句読点、最後の句点。"
             "どこまで縮められるか、同じ記号を何度か挟みながら実際の位置を確かめる。")
    for size, kind, body in ((10, "mixed", mixed), (11, "mixed", mixed), (12, "mixed", mixed),
                             (10, "latin", latin), (11, "latin", latin), (12, "latin", latin),
                             (10, "fences", fences), (11, "stops", stops)):
        sample = root / f"{size}-{kind}"
        sample.mkdir()
        tex = PTEX_TEX.replace("@", str(size)) + body + "\n\\end{document}\n"
        yu = PTEX_YU.replace("@", str(size)) + body.replace("$x$", "$ x $").replace("$C$", "$ C $") + "\n"
        typeset(sample, tool, yu, tex)
        expected = ptex_positions(sample, "original.pdf")
        actual = ptex_positions(sample, "native.pdf")
        for i, (x, u) in enumerate(zip(expected, actual, strict=True)):
            if abs(x - u) > 0.001:
                raise ValueError((sample.name, i, x, u))


def check_ptex_list_spacing(root, tool):
    # Only the larger of \itemsep and the display skip survives.
    # The next item's paragraph adds \parsep in either case.
    for spacing in ("0.25", "1.5"):
        tex = PTEX_TEX.replace("@", "11").replace(
            r"\begin{document}", r"\usepackage{enumitem}\begin{document}") + r"""
\begin{enumerate}[itemsep=@em,leftmargin=2em,topsep=0.35em]
\item This sentence is long enough to require a normal skip after the formula.
\[x=y\]
\item Short.
\[y=z\]
\item Last.
\end{enumerate}
\end{document}
""".replace("@", spacing)
        yu = PTEX_YU.replace("@", "11") + r"""
\enumerate(spacing=@, margin=2, around=0.35):
    1. This sentence is long enough to require a normal skip after the formula.

        $$ x = y $$

    2. Short.

        $$ y = z $$

    3. Last.
""".replace("@", spacing)
        typeset(root, tool, yu, tex)

    # thebibliography is a first-level list. An explicit \itemsep
    # replaces only that register, leaving \parsep untouched.
    for size in ("10", "11", "12"):
        for override in (False, True):
            tex = PTEX_TEX.replace("@", size) + r"""\begin{thebibliography}{9}
@
\bibitem{a}Alpha.
\bibitem{b}Beta.
\bibitem{c}Gamma.
\end{thebibliography}
\end{document}
""".replace("@", r"\setlength{\itemsep}{1.5pt}" if override else "")
            yu = PTEX_YU.replace("@", size) + r"""
\reference_section(widest="9", @"References"):
    \bibitem("a", "1")Alpha.

    \bibitem("b", "2")Beta.

    \bibitem("c", "3")Gamma.
""".replace("@", "itemsep=1.5, " if override else "")
            typeset(root, tool, yu, tex)
            # At 11 and 12pt the half-em label separator differs from
            # the 5pt horizontal skip used by an amsthm proof heading.
            def positions(doc):
                tree = ET.fromstring(run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", doc))
                return [float(c.get("x")) for c in tree.iter("char") if c.get("c") in ("A", "B", "G")]
            expected, actual = positions("original.pdf"), positions("native.pdf")
            if len(expected) != 3 or any(abs(x-y) > 0.12 for x, y in zip(expected, actual, strict=True)):
                raise ValueError((size, expected, actual))


def check_ptex_math(root, tool):
    # Use both a single inline box and a centered stack. A width rounded
    # to 1/1000 em per atom moves the last parenthesis and the shorter rows.
    tex = PTEX_TEX.replace("@", "12") + r"""
写像の値 $f(x)$ を比較する。
\[
\begin{gathered}
a=b+c\\
d=e+f\\
g=h+i
\end{gathered}
\]
次の段落。
\end{document}
"""
    yu = PTEX_YU.replace("@", "12") + r"""
写像の値 $ f(x) $ を比較する。

$$
    gathered(a=b+c; d=e+f; g=h+i)
$$

次の段落。
"""
    typeset(root, tool, yu, tex)
    expected = ptex_positions(root, "original.pdf", ascii_only=True)
    actual = ptex_positions(root, "native.pdf", ascii_only=True)
    if len(expected) != 19 or any(abs(a - b) > 0.001 for a, b in zip(expected, actual, strict=True)):
        raise ValueError((expected, actual))
    if os.environ.get("TEX_SYMBOLS"):
        doc = ET.fromstring(run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", "native.pdf"))
        math = ptex_companion_text(doc)
        if math != "f(x)a=b+cd=e+fg=h+i":
            raise ValueError(math)

    # The first line has breakable binary glue. At 10.95 pt, scaling
    # the italic correction with the width changes the next kanjiskip.
    body = ("本文に数式$x+y$を置くときと、左辺を$A$にして右辺を$B$にするときの空きを比べる。"
            "ここで写像$f:X\\to Y$を取り、任意の点$x\\in X$で値$f(x)$を調べる。")
    tex = PTEX_TEX.replace("@", "11") + body + "\n\\end{document}\n"
    yu = PTEX_YU.replace("@", "11") + (
        "本文に数式$ x+y $を置くときと、左辺を$ A $にして右辺を$ B $にするときの空きを比べる。"
        "ここで写像$ f:X -> Y $を取り、任意の点$ x in X $で値$ f(x) $を調べる。\n")
    sample = root / "inline"
    sample.mkdir()
    typeset(sample, tool, yu, tex)
    expected = ptex_positions(sample, "original.pdf")
    actual = ptex_positions(sample, "native.pdf")
    if any(abs(a - b) > 0.001 for a, b in zip(expected, actual, strict=True)):
        raise ValueError((expected, actual))

    # A wide lower or upper script determines the width independently.
    # Check the following text after an ellipsis and a nested subscript
    # with an italic correction at both script levels.
    tex = PTEX_TEX.replace("@", "11") + r"""
$x_i^l,\ldots,x_m^l$Z

$J_{f_m}$Q

$f^L_h f^L_h$R
\end{document}
"""
    yu = PTEX_YU.replace("@", "11") + r"""
$ x_i^l, dots.h, x_m^l $Z

$ J_(f_m) $Q

$ f^L_h f^L_h $R
"""
    compare_math_anchors(sample, tool, yu, tex, ["Z", "Q", "R"], .002)


def check_substack_pitch(root, tool):
    # amsmath's subarray uses script-size symbol and extension fonts.
    # A deep first row meets the second via \lineskip, not \baselineskip.
    # Four low rows must keep the same num3 + denom2 pitch throughout.
    tex = TEX.replace("@", "0").replace(
        r"\begin{document}", r"\usepackage{amsmath,amssymb}\begin{document}\pagestyle{empty}")
    tex = tex.replace("BODY", r"""本文。
\[
\inf_{\substack{x\in X(y)\\S\subset X\times Y}}\max f
\]
続き。
\[
\min_{\substack{a\\b}} F
\]
続き。
\[
\min_{\substack{a\\c\\e\\u}} F
\]
以上。""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", r"""本文。
$$ limits("inf")_(substack(x in X(y); S subset X times Y))limits("max") f $$
続き。
$$ limits("min")_(substack(a;b)) F $$
続き。
$$ limits("min")_(substack(a;c;e;u)) F $$
以上。""")
    original, _, _ = typeset(root, tool, yu, tex)
    check_export_rows(root, original)


def check_parskip_break(root, tool):
    if not shutil.which("pdflatex"):
        return
    # Thirty-six earlier paragraph skips have no natural width.
    # Their stretch makes the break before "Consider" less costly
    # than shrinking a display immediately below it.
    body = "\n\n".join(f"Row {n}." for n in range(1, 38)) + r"""

Consider the following equation in two variables.

$$ x=y $$

Now continue.

More.
"""
    for option in ("", "parskip=0, "):
        call = f'article(margin=25, height=165.6, folio="none", {option}manuscript::get())'
        source = YU.split("jsarticle(")[0] + call + "\n...\n\n" + body
        (root / "article.yu").write_text(source, encoding="utf8")
        run(root, tool, "article.yu", "-o", "native.pdf")
        run(root, tool, "article.yu", "-o", "export.tex")
        tex = (root / "export.tex").read_text()
        if (r"\setlength{\parskip}" in tex) != bool(option):
            raise ValueError((option, tex[:600]))
        run(root, "pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "export.tex")
        for f in ("native.pdf", "export.pdf"):
            pages = [p for p, _, text in rows(root, f) if text == "x=y"]
            if pages != ([0] if option else [1]):
                raise ValueError((option, f, pages))


def check_fraction_pins(root, tool):
    # The outer list reads the stretched baseline before \small. The
    # centred picture and the table have the class's scaled \lineskip.
    tex = r"""\documentclass[uplatex,dvipdfmx,nomag*,11pt,a4paper]{jsarticle}
\usepackage[margin=25mm]{geometry}
\usepackage{tikz}
\linespread{1.06}
\setlength{\parskip}{3pt}
\begin{document}
\pagestyle{empty}
\begin{center}見出し\end{center}
\begin{quote}\small 引用文。\end{quote}
本文。
\begin{center}
\begin{tikzpicture}
\draw[thin] (0,0)--(2,0);
\node[above] at (1,.12) {$\frac{3}{4}$};
\node[below] at (1,-.06) {\small $1$};
\end{tikzpicture}
\end{center}
説明。

\noindent\begin{tabular*}{\linewidth}{@{}l@{\extracolsep{\fill}}ll@{}}
\hline
甲 & 乙 & 丙 \\ 丁 & 戊 & 己 \\
\hline
\end{tabular*}

終了。
\end{document}"""
    yu = r"""use std::mark::sketch::{*, sketch, segment, pin}
use std::mark::ams::math::*
""" + YU.split("jsarticle(")[0] + r"""jsarticle(size=11, margin=25, magnify=false, fixed=true, stretch=1.06, parskip=3, folio="none", manuscript::get())
...

\center:
    見出し

\quote(9):
    引用文。

本文。

\sketch:
    \segment((0, 0), (2, 0))

    \pin(side="above", (1, 0.12))[$ frac(3,4) $]

    \pin(side="below", size=9, (1, -0.06))[$ 1 $]

説明。

\table(spread=100, centered=false, padding=6)[l,l,l]:
    \row(above="line")[甲 & 乙 & 丙]

    \row(below="line")[丁 & 戊 & 己]

終了。
"""
    a, _, result = typeset(root, tool, yu, tex)
    check_export_rows(root, a)
    picture = result.split(r"\begin{tikzpicture}")[1].split(r"\end{tikzpicture}")[0]
    if r"\frac{3}{4}" not in picture or r"\small" not in picture or r"\fontsize" in picture:
        raise ValueError(picture)


def check_spread_table(root, tool):
    # The first table replaces its first fixed gap with stretchable glue.
    # In the second table the glue starts at the edge, giving equal gaps.
    tex = TEX.replace("@", "0").replace(r"\begin{document}", "\\usepackage{array}\n\\begin{document}\n\\pagestyle{empty}")
    tex = tex.replace("BODY", r"""\section*{\S4では}
\noindent\begin{tabular*}{\linewidth}{@{}l@{\extracolsep{\fill}}ll@{}}
\hline
A & B & C \\
DD & EE & FF \\
\hline
\end{tabular*}

\begin{center}
\begin{tabular*}{.8\linewidth}{@{\extracolsep{\fill}}lll@{}}
\hline
G & H & I \\
JJ & KK & LL \\
\hline
\end{tabular*}
\end{center}""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", r"""\section_title[\section_sign;4では]

\table(spread=100, centered=false, padding=6)[l,l,l]:
    \row(above="line")[A & B & C]

    \row(below="line")[DD & EE & FF]

\table(spread=80)[l,l,l]:
    \row(above="line")[G & H & I]

    \row(below="line")[JJ & KK & LL]""")
    rows_tex, _, result = typeset(root, tool, yu, tex)
    if (r"\begin{tabular*}{\linewidth}" not in result or
            r"\begin{tabular*}{0.80\linewidth}" not in result or
            result.count(r"@{\extracolsep{\fill}}") != 2 or r"\resizebox" in result):
        raise ValueError(result)
    check_export_rows(root, rows_tex)

    def letters(pdf):
        data = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        return [(ch.get("c"), float(ch.get("x")), float(font.get("size")))
                for font in ET.fromstring(data).iter("font") for ch in font.iter("char")
                if "A" <= ch.get("c") <= "L"]

    original = letters("original.pdf")
    if len(original) != 18:
        raise ValueError(original)
    for name in ("native.pdf", "export.pdf"):
        actual = letters(name)
        for (c, x, size), (d, u, pt) in zip(original, actual, strict=True):
            if c != d or abs(x - u) > .04 or abs(size - pt) > .01:
                raise ValueError((name, (c, x, size), (d, u, pt)))


def check_column_style(root, tool):
    # The default is attached to column 2 across rows. A local ink only
    # interrupts it; \multicolumn supplies its own independent template.
    tex = TEX.replace("@", "0").replace(r"\begin{document}", "\\usepackage{array,xcolor}\n\\begin{document}\n\\pagestyle{empty}")
    tex = tex.replace("BODY", r"""本文。

\begin{center}
\begin{tabular}{p{70pt}>{\raggedright\arraybackslash\leavevmode\color[RGB]{20,90,200}\small}p{85pt}}
A & B\textcolor[RGB]{200,40,40}{C}D \\
\multicolumn{2}{l}{E} \\
F & G \\
\end{tabular}
\end{center}

終わり。""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", r"""本文。

\table[70pt,l:85pt]:
    \column_style(2, size=9, color="#145AC8")

    \row[A & B\textcolor(200,40,40)[C]D]

    \cells:
        \multicolumn(2, "left")

        E

    \row[F & G]

終わり。""")
    a, _, result = typeset(root, tool, yu, tex)
    directive = r">{\raggedright\arraybackslash\leavevmode\color[RGB]{20,90,200}\small}p"
    if result.count(directive) != 1:
        raise ValueError(result[-900:])
    check_export_rows(root, a)

    def samples(pdf):
        data = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        return {ch.get("c"): (float(font.get("size")), ch.get("color"))
                for font in ET.fromstring(data).iter("font") for ch in font.iter("char")
                if ch.get("c") in "ABCDEFG"}
    expected = samples("original.pdf")
    if len(expected) != 7 or expected["A"][0] <= expected["B"][0] or expected["B"][1] == expected["C"][1]:
        raise ValueError(expected)
    for pdf in ("native.pdf", "export.pdf"):
        actual = samples(pdf)
        for key, (size, color) in expected.items():
            got, ink = actual[key]
            if abs(size - got) > .04 or ink != color:
                raise ValueError((pdf, key, expected, actual))


def check_compact_parskip(root, tool):
    if not shutil.which("xelatex"):
        return
    # enumitem's nosep replaces the surrounding paragraph skip between
    # entries. Both ends of the list still see the document's parskip.
    src = YU.split("jsarticle(")[0] + r"""
xearticle(size=10, stock="a4", margin=23, parskip=3.5, stretch=1.22, english=true, manuscript::get())
...

Before.

\enumerate(compact=true, around=0.4):
    1. First.

    2. Second.

    3. Third.

After.

Last.
"""
    (root / "article.yu").write_text(src, encoding="utf8")
    run(root, tool, "article.yu", "-o", "native.pdf")
    run(root, tool, "article.yu", "-o", "export.tex")
    run(root, "xelatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "export.tex")
    def markers(pdf):
        return [y for page, y, text in rows(root, pdf)
                if any(w in text for w in ("Before", "First", "Second", "Third", "After", "Last"))]
    n, t = markers("native.pdf"), markers("export.pdf")
    if len(n) != 6 or len(t) != 6 or any(abs(a - b) > .03 for a, b in zip(n, t)):
        raise ValueError((n, t))


def check_manual_line_gap(root, tool):
    # jsclasses magnifies explicit dimensions even inside a minipage.
    # Compare the actual baselines on both sides of an ordinary break.
    tex = TEX.replace("@", "0").replace("10pt", "11pt").replace("BODY",
        r"""Alpha\\[4pt]Beta\\Gamma\\[-2pt]Delta

Epsilon.""")
    yu = YU.replace("@", "0").replace("margin=25,", "size=11, margin=27.375,").replace("BODY",
        r"""Alpha\linebreak(4.0)Beta\newline()Gamma\linebreak(-2.0)Delta

Epsilon.""")
    a, _, result = typeset(root, tool, yu, tex)
    if len(a) != 5 or r"\\[4pt]" not in result or r"\\[-2pt]" not in result:
        raise ValueError((a, result[-500:]))
    check_export_rows(root, a)


def check_longtable_panels(root, tool):
    # A declaration in vertical mode starts a p-column with a special.
    # The next heading sees the depth outside the longtable alignment.
    tex = TEX.replace("@", "0").replace(
        r"\begin{document}", "\\usepackage{longtable,array,xcolor}\n\\begin{document}\n\\pagestyle{empty}")
    tex = tex.replace("BODY", r"""\section*{One}
\begin{longtable}{p{70pt}>{\raggedright\arraybackslash\leavevmode\color[RGB]{20,90,200}\small}p{85pt}}
\color[RGB]{200,40,40}A & B \\
\end{longtable}
\section*{Two}
\noindent\begin{minipage}[c]{0.4\linewidth}
C\\[4pt]D\\E\\F
\end{minipage}\hfill%
\begin{minipage}[c]{0.5\linewidth}
G
\end{minipage}
\begin{longtable}{p{70pt}p{85pt}}
H & I \\
\end{longtable}
\section*{Three}
End.""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", r"""\section_title[One]

\table(centered=false, long="c")[70pt,l:85pt]:
    \column_style(2, size=9, color="#145AC8")

    \cells:
        \cell()

        \textcolor(200,40,40):
            \in_text[A]

        \cell()

        B

\section_title[Two]

\noindent()

\my left_pane:
    C\linebreak(4.0)D\newline()E\newline()F

\minipages(widths=(0.4, 0.5), align = "center", left_pane):
    G

\table(centered=false, long="c")[70pt,85pt]:
    \row[H & I]

\section_title[Three]

End.""")
    a, _, result = typeset(root, tool, yu, tex)
    if result.count(r"\color[RGB]{200,40,40}") != 1 or r"\textcolor[RGB]{200,40,40}" in result:
        raise ValueError(result[-1200:])
    check_export_rows(root, a)


def check_column_math(root, tool):
    # The small design has 6pt subscripts. Scaling a 10pt box afterwards
    # leaves the scripts and the width of every symbol too large or small.
    # The final strut in a p-column also follows its last ideograph.
    tex = TEX.replace("@", "0").replace(
        r"\begin{document}", "\\usepackage{array}\n\\begin{document}\n\\pagestyle{empty}")
    tex = tex.replace("BODY", r"""前。

\begin{center}
\begin{tabular}{p{70pt}>{\raggedright\arraybackslash\small}p{44pt}}
$p_1$ & $p_2$\\
\multicolumn{2}{l}{$p_3$}\\
$p_4$ & $p_5$\\
A & 以前の事実等．\\
\end{tabular}
\end{center}

End $p_6$.""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", r"""前。

\table[70pt,l:44pt]:
    \column_style(2, size=9)

    \row[$ p_1 $ & $ p_2 $]

    \cells:
        \multicolumn(2, "left")

        \in_text[$ p_3 $]

    \cells:
        \cell()

        \in_text[$ p_4 $]

        \cell()

        \in_text[$ p_5 $]

    \row[A & 以前の事実等．]

End $ p_6 $.""")
    a, _, _ = typeset(root, tool, yu, tex)
    check_export_rows(root, a)
    for pdf in ("native.pdf", "original.pdf", "export.pdf"):
        xml = ET.fromstring(run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf))
        digits = {ch.get("c"): float(font.get("size")) for font in xml.iter("font")
                  for ch in font.iter("char") if ch.get("c") in "123456"}
        if len(digits) != 6 or any(abs(v - (6 if k in "25" else 7) * 72 / 72.27) > .04
                                   for k, v in digits.items()):
            raise ValueError((pdf, digits))


def check_parenthesized_distance(root, tool):
    # The four subtractions each contribute two flexible skips. Boxing
    # the second absolute value moves the final あ to the next line.
    start = "この区間の差分は$ |t-s|(1-|t-s|)W_a(h-W_a)"
    end = " $である．この条件を満たす場合を考える．"
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"\noindent " + start
    tex += r" \ge 0 $である．また$ \gamma_t^a=(1-t)\alpha_{a,0}+t\alpha_{a,1}" + end
    yu = HEAD_LIST_YU.split("上の結果")[0] + "\\noindent()\n\n" + start
    yu += " >= 0 $である．また$ gamma_t^a=(1-t)alpha_(a,0)+t alpha_(a,1)" + end
    rows_tex, _, _ = typeset(root, tool, yu + "\n", tex + "\n\\end{document}\n")
    if not any(text.endswith("であ") for _, _, text in rows_tex):
        raise ValueError(rows_tex)
    check_export_rows(root, rows_tex)


def check_js_alignment_tags(root, tool):
    # With the same measure, the three numbered rows respectively
    # fit, shift the whole group, or lower the number within the row.
    tex = TEX.replace("@", "0").replace(
        r"\begin{document}", "\\usepackage{amsmath}\n\\begin{document}\n\\pagestyle{empty}")
    yu = "use std::mark::ams::math::*\n" + YU.replace("@", "0").replace(
        "width=83,", 'width=83, equations="document", folio="none",')
    t = y = ""
    for n, label in [(28, "i"), (35, "j"), (40, "k")]:
        digits = ("1234567890" * 4)[:n]
        t += r"""次の式。
\begin{align}
A &= B \notag \\
C &= DIGITS\label{eqID}
\end{align}
以上。

""".replace("DIGITS", digits).replace("ID", label)
        y += r"""次の式。

\align:
    $$
        A & =B
    $$
    $$:eqID
        C & =DIGITS
    $$

以上。

""".replace("DIGITS", digits).replace("ID", label)
    tex = tex.replace("BODY", t)
    yu = yu.replace("BODY", y)
    compare_math_anchors(root, tool, yu, tex, list("ABC以" * 3), .12)
    for name in ("original.pdf", "native.pdf"):
        lines = rows(root, name)
        if [line for _, _, line in lines if line.startswith("(")] != ["(3)"]:
            raise ValueError(lines)


def check_js_alignment_japanese_tags(root, tool):
    # A Japanese appendix prefix makes the tag wide enough to shift
    # the group even though each row already fits beside its number.
    digits = ("1234567890" * 6)[:53]
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""\pagestyle{empty}
次の式。
\begin{align}
A &= B \notag \\
C &= D \tag{付録A.1} \\
E &= DIGITS \tag{付録A.2}
\end{align}
以上。
\end{document}
""".replace("DIGITS", digits)
    yu = "use std::mark::ams::math::*\n" + HEAD_LIST_YU.split("上の結果")[0].replace(
        "size=11,", 'size=11, folio="none",')
    yu += r"""次の式。

\align:
    $$
        A & =B
    $$
    $$
        C & =D \tag("付録A.1")
    $$
    $$
        E & =DIGITS \tag("付録A.2")
    $$

以上。
""".replace("DIGITS", digits)
    compare_math_anchors(root, tool, yu, tex, list("BCDE以"), .16)


def check_js_alignment_columns(root, tool):
    # Each row uses the same axes, including a row without a right pair.
    # Changing the measure should move both pairs, not just the tags.
    for width in (83, 120):
        tex = TEX.replace("@", "0").replace("right=102mm", f"right={185-width}mm")
        tex = tex.replace(r"\begin{document}", "\\usepackage{amsmath}\n\\begin{document}")
        tex = tex.replace("BODY", r"""\pagestyle{empty}
次式を得る。
\begin{align}
A &= B \label{x}\\
C &= D, & E &= F \label{y}
\end{align}
従う。""")
        yu = "use std::mark::ams::math::*\n" + YU.replace("@", "0").replace(
            "width=83,", f'width={width}, equations="document", folio="none",')
        yu = yu.replace("BODY", r"""次式を得る。

\align:
    $$:x
        A & =B
    $$

    $$:y
        C & =D, & E & =F
    $$

従う。""")
        compare_math_anchors(root, tool, yu, tex, list("ABCDEF"), .25)
        # In a boxed aligned the gutter is fixed at 10pt, independent
        # of the available line width and of the class magnification.
        boxed = tex.replace(r"\begin{align}", r"\[\begin{aligned}").replace(
            r"\end{align}", r"\end{aligned}\]").replace(r"\label{x}", "").replace(r"\label{y}", "")
        draft = yu[:yu.index(r"\align:")] + r"""$$:
    A & =B \
    C & =D, & E & =F
$$

従う。"""
        compare_math_anchors(root, tool, draft, boxed, list("ABCDEF"), .25)


def check_math_offsets_and_long_negation(root, tool):
    # A physical skip uses the class magnification and retains the
    # ord/rel glue at the alignment axis. The slash has zero advance.
    tex = r"""\documentclass[uplatex,dvipdfmx,11pt]{jsarticle}
\usepackage{amsmath,amssymb}
\begin{document}
\begin{align*}
A &\le B\\
C &\hspace{38mm}\le D\\
E &\hspace{1.5em}\le F\\
G &\hspace{-2pt}\le H
\end{align*}
\[
I\not\longrightarrow J\qquad K\not\longleftarrow L\qquad M\not\longleftrightarrow N
\]
\[
O\not\Longrightarrow P\qquad Q\not\Longleftarrow R\qquad S\not\Longleftrightarrow T
\]
\[
x_{U\not\longrightarrow V}\quad x_{W\hspace{1em}X}\quad Y\nrightarrow Z
\]
\end{document}"""
    yu = r"""use std::mark::ams::math::{*, align}
use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(size=11, manuscript::get())
...
\align:
    $$ A & <= B $$

    $$ C & hspace(38mm) <= D $$

    $$ E & hspace(1.5em) <= F $$

    $$ G & hspace(-2pt) <= H $$

$$ I arrow.r.long.not J wide K arrow.l.long.not L wide M arrow.l.r.long.not N $$

$$ O arrow.r.double.long.not P wide Q arrow.l.double.long.not R wide S arrow.l.r.double.long.not T $$

$$ x_(U arrow.r.long.not V) quad x_(W hspace(1em) X) quad Y arrow.r.not Z $$
"""
    anchors = list("A≤BC≤DE≤FG≤HI\u0338JK\u0338LM\u0338NO\u0338PQ\u0338RS\u0338TU\u0338VWXYZ")
    # A fallback MATH solidus uses a different origin for the same ink.
    if not os.environ.get("TEX_SYMBOLS"):
        anchors = [c for c in anchors if c != "\u0338"]
    compare_math_anchors(root, tool, yu, tex, anchors, .12)


def check_cases_skip_in_theorem(root, tool):
    # The cases array is an inner atom even before an explicit skip.
    # Both its intercolumn material and text skips use the surrounding
    # font's quad. Test upright text and the italic body of a theorem.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""前。
\[
A=\begin{cases}B&C\\ D&E\end{cases}\qquad F
\]
\begin{lemma}後。
\[
G=\begin{cases}H&I\\ J&K\end{cases}\qquad L\hspace{2em}M
\]
\end{lemma}
\end{document}"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + r"""前。

$$ A = cases(B & C, D & E) wide F $$

\lemma:
    後。

    $$ G = cases(H & I, J & K) wide L hspace(2em) M $$
"""
    compare_math_anchors(root, tool, yu, tex, list("ABCDEFLGHIJKLM"), .12)


def check_japanese_math_period(root, tool):
    # The period interrupts only the preceding inter-script gap.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""前。
\[
A\text{甲}.\text{乙}B
\]
\[
C\text{丙}.
\]
\end{document}"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + r"""前。

$$ A"甲"."乙"B $$

$$ C"丙". $$
"""
    compare_math_anchors(root, tool, yu, tex, list("A甲.乙BC丙."), .12)


def check_japanese_fraction_edges(root, tool):
    # The two text runs adjoining a fraction do not receive the
    # inter-script space used next to an ordinary Latin character.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""前。
\[
A\text{甲}\frac{B}{C}\text{乙}D\qquad E\text{丙}F
\]
\[
G\quad\frac{H}L\text{丁}\qquad I
\]
\end{document}"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + r"""前。

$$ A"甲"frac(B,C)"乙"D wide E"丙"F $$

$$ G quad frac(H,L)"丁" wide I $$
"""
    compare_math_anchors(root, tool, yu, tex, list("A甲BC乙DE丙FGHL丁I"), .12)


def check_bold_scripts(root, tool):
    # amsbsy puts \boldsymbol in a box. Its superscript must clear the
    # nucleus, which can also change the size of the surrounding bars.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""先。
\[
  a\left|\boldsymbol{L}'\right|b
  \leq c\left\|\boldsymbol{L}'\right\|_{n}d
\]
\[
  e\left\|L'\right\|_{k}f
  \leq g\left|\mathbf{L}'\right|h
\]
後。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + """先。

$$ a lr(| bold(italic(L))^prime |) b <= c lr(|| bold(italic(L))^prime ||)_n d $$

$$ e lr(|| L^prime ||)_k f <= g lr(| bold(L)^prime |) h $$

後。
"""
    compare_math_anchors(root, tool, yu, tex, list("先abcndekfgh後"), .05)

    # In \bm{Q_i(z)} the script is inside the bold expression. Its
    # baseline is set by sub1, without an extra drop from the tail of Q.
    tex = HEAD_LIST_TEX.split("上の結果")[0].replace(
        "amsmath,", "amsmath,bm,xcolor,") + r"""先。
\[
  \begingroup\setlength{\fboxsep}{2.5pt}\colorbox{yellow}{$\bm{Q_i(z)}$}\endgroup
\]
後。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0].replace("my lemma", """use std::mark::ams::math::{highlight}
my focus arg = highlight {pad:2500, heavy:true} arg
my lemma""") + """先。

$$ focus(Q_i(z)) $$

後。
"""
    compare_math_anchors(root, tool, yu, tex, list("先Qi(z)後"), .10)

    # The first \min inherits bold upright letters from \bm while
    # the next one, outside the highlight, keeps the regular face.
    tex = tex.split("先。")[0] + r"""先。$\begingroup\setlength{\fboxsep}{2.5pt}\colorbox{yellow}{$\bm{b_{\min}}$}\endgroup = \min_j b_j$。
\end{document}
"""
    yu = yu.split("先。")[0] + '先。$ focus(b_(limits("min"))) = limits("min")_j b_j $。\n'
    compare_math_anchors(root, tool, yu, tex, list("先bmin=minjbj"), .05)


def check_claim_line(root, tool):
    # A forward reference includes the name, a tied word space and
    # hyperref's trailing empty box. A bare number keeps its normal glue.
    source = r"""甲\ref:first;乙\number_ref:first;丙。

\claim(3):
    \lemma(ref="first"):
        交点の個数
"""
    yu = ("use std::mark::ams::theorem::*\n" + YU).replace("@", "0").replace("BODY", source)
    tex = TEX.replace("@", "0").replace("BODY", r"甲補題~3\null 乙3丙。")
    compare_math_anchors(root, tool, yu, tex, list("甲乙丙"), .05)

    # The lemma used as a JS claim is a one-line heading with a right tab.
    # Its automatic separator must not move the body to a new line.
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*
use std::mark::ams::theorem::*
jsarticle(size=11, parindent=0, custom=true, manuscript::get())
...

\claim(3):
    \lemma(ref="first"):
        交点の個数　\link_to("dest")[証明]\thinspace()\scriptsize[p.\page_number:dest;]

続く段落。

\lemma(ref="other"):
    通常の本文。

#:dest 証明

\ref:first;
"""
    (root / "article.yu").write_text(yu, encoding="utf8")
    run(root, tool, "article.yu", "-o", "native.pdf")
    lines = rows(root, "native.pdf")
    heads = [(i, text) for i, (_, _, text) in enumerate(lines) if text.startswith("補題")]
    if (len(heads) < 2 or heads[0][1] != "補題3交点の個数証明p.1"
            or lines[heads[0][0] + 1][2] != "続く段落。"
            or lines[heads[1][0] + 1][2] != "通常の本文。"):
        raise ValueError(lines)
    xml = ET.fromstring(run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", "native.pdf"))
    positions = [(float(c.get("x")), float(c.get("y"))) for c in xml.iter("char")
                 if c.get("c") in ("交", "証")]
    (left, top), (right, baseline) = positions[:2]
    if right - left < 150 or abs(top - baseline) > .05:
        raise ValueError(positions)


def check_sans_number(root, tool):
    # A live formula number and the same digit typed into the same
    # script style should use the same sans-serif font and baseline.
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::ams::math::{*, overset}
use std::mark::print::*
jsarticle(equations="document", manuscript::get())
...

$$:test
    x=y
$$

$$ a overset(sans((\refnum("test"))),<=) b wide a overset(sans((1)),<=) b $$
"""
    (root / "article.yu").write_text(yu, encoding="utf8")
    run(root, tool, "article.yu", "-o", "native.pdf")
    xml = ET.fromstring(run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", "native.pdf"))
    digits = [(f.get("name"), float(f.get("size")), float(c.get("y")))
              for f in xml.iter("font") for c in f.iter("char")
              if unicodedata.normalize("NFKC", c.get("c")) == "1" and float(f.get("size")) < 9]
    if (len(digits) != 2 or digits[0][:2] != digits[1][:2]
            or abs(digits[0][2] - digits[1][2]) > .05):
        raise ValueError(digits)


def check_js_limit_text(root, tool):
    # The script \text box carries the JFM height and depth, even if
    # the particular kana have shorter outlines. Check both the lower
    # limit itself and the vertical position of subsequent paragraphs.
    tex = HEAD_LIST_TEX.split("上の結果")[0].replace("amsmath,", "amsmath,amssymb,") + r"""先。
\[
  \sup_{I\subset\mathbb{R}\text{は閉区間}} f(I)
\]
後。

次。
\[
  \inf_{\substack{I\subset\mathbb{R}\\I\text{は有界}}} g(I)
\]
末。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + """先。

$$ limits("sup")_(I subset bb(R)"は閉区間") f(I) $$

後。

次。

$$ limits("inf")_(substack(I subset bb(R); I"は有界")) g(I) $$

末。
"""
    compare_math_anchors(root, tool, yu, tex, list("先閉後次有末"), .05)


def check_js_script_text(root, tool):
    # The Japanese gaps around a text fragment in a subscript keep the
    # surrounding text size. A preceding control space is independent.
    tex = TEX.replace("@", "0").replace(r"\begin{document}", "\\usepackage{amsmath}\n\\begin{document}")
    tex = tex.replace("BODY", r"""\pagestyle{empty}
例。
\[
\bigcup_{X,\ Y\text{は有限}Z} A
\]""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", '例。\n\n$$ union.big_(X,space Y"は有限"Z) A $$')
    compare_math_anchors(root, tool, yu, tex, list("XYは有限ZA"), .25)
    # A nested script ends with a box. The inter-script space goes
    # before the closing CMSY brace, not immediately after the box.
    tex = tex.replace(r"\bigcup_{X,\ Y\text{は有限}Z} A", r"X_{\{i_B\text{が異なる}\}} A")
    yu = yu.replace('union.big_(X,space Y"は有限"Z) A', 'X_(fixed(brace.l i_B"が異なる" brace.r)) A')
    compare_math_anchors(root, tool, yu, tex, list("XiBが異なるA"), .5)


def check_inner_product_glue(root, tool):
    # The skips around the tensor product share line justification
    # with the neighboring Japanese text inside a short inline formula.
    body = "二つの引数に対して，$FORM$の値の差を考える。このとき，次の評価が成り立つ。"
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",').replace(
        "BODY", body.replace("FORM", " lr(angle.l R,u times.circle v angle.r) "))
    tex = TEX.replace("@", "0").replace(
        "BODY", "\\pagestyle{empty}\n" + body.replace("FORM", r"\langle R,u\otimes v\rangle"))
    typeset(root, tool, yu, tex)
    expected = ptex_positions(root, "original.pdf")
    actual = ptex_positions(root, "native.pdf")
    for i, (x, u) in enumerate(zip(expected, actual, strict=True)):
        if abs(x - u) > .04:
            raise ValueError((i, x, u))


def check_word_space_and_parenthesis_scripts(root, tool):
    # A control space keeps the classes of its neighbors. Scripts on
    # \left(...\right) use the height of the entire inner formula.
    yu, tex = inline_article(145)
    yu += r"""Test $ A space B, space C space = space D $

Test $ lr((x))^(1 slash 2) + (x)^2 + lr((y_i))_j $

Test $ lr((B_(i,j) || X_k ||_p^2))^(1 slash 2) $
"""
    tex += r"""Test $A\ B,\ C\ =\ D$

Test $\left(x\right)^{1/2} + (x)^2 + \left(y_i\right)_j$

Test $\left(B_{i,j}\|X_k\|_p^2\right)^{1/2}$
\end{document}
"""
    compare_math_anchors(root, tool, yu, tex, list("ABCDx12x2yijBijXk2p12"), .08)
    run(root, tool, "article.yu", "-o", "export.tex")
    out = (root / "export.tex").read_text(encoding="utf8")
    for pattern in (r"A \ B", r"\left(x\right)^{", r"\left(y_{i}\right)_{j}"):
        if pattern not in out:
            raise ValueError((pattern, out))


def check_brace_spacing(root, tool):
    # fontmath.ltx uses \mathop for both braces, even without a note.
    # A period is Ord, a comma is Punct and the arrow stays a relation.
    yu, tex = inline_article(145)
    yu += r"""Test $ A underbrace(x+y) B overbrace(y+x) C $

Test $ D underbrace(x+y,text=n) E overbrace(y+x,text=m) F $

Test $ G underbrace(x+y,text=n), H overbrace(y+x,text=m). I $

Test $ J underbrace(x+y,text=n) xrightarrow(space cal(M) space) underbrace(y+x,text=m). K $
"""
    tex += r"""Test $A\underbrace{x+y}B\overbrace{y+x}C$

Test $D\underbrace{x+y}_{n}E\overbrace{y+x}^{m}F$

Test $G\underbrace{x+y}_{n},H\overbrace{y+x}^{m}.I$

Test $J\underbrace{x+y}_{n}\xrightarrow{\ \mathcal M\ }\underbrace{y+x}_{m}.K$
\end{document}
"""
    compare_math_anchors(root, tool, yu, tex, list("ABCDEFGHIJK"), .08)


def check_brace_ink(root, tool):
    # Include both the minimum four-tip span and extended horizontal rules.
    yu, tex = inline_article(145)
    yu += r"""
$$ underbrace(x,text=n) + overbrace(y,text=m) $$

$$ underbrace(a+b+c+d,text=p) + overbrace(a+b+c+d,text=q) $$
"""
    tex += r"""
\[\underbrace{x}_{n}+\overbrace{y}^{m}\]
\[\underbrace{a+b+c+d}_{p}+\overbrace{a+b+c+d}^{q}\]
\end{document}
"""
    compare_math_anchors(root, tool, yu, tex, list("nmpq"), .08)
    xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", "native.pdf")
    marks = [c for c in ET.fromstring(xml).iter("char") if c.get("c") in ("⏟", "⏞")]
    if [m.get("c") for m in marks] != list("⏟⏞⏟⏞"):
        raise ValueError("expected one selectable character per brace")

    # Use the positions of the four CMEX10 glyphs, independent of the
    # native output. The rule occupies the first .12 em above the origin.
    xml = run(root, "mutool", "draw", "-q", "-F", "trace", "-o", "-", "original.pdf")
    tips = []
    for text in ET.fromstring(xml).iter("fill_text"):
        a, b, c, d, e, f = map(float, text.get("transform").split())
        for span in text.iter("span"):
            em = float(span.get("trm").split()[0])
            for g in span.findall("g"):
                if g.get("glyph", "").startswith("bracehtip"):
                    x, y = float(g.get("x")), float(g.get("y")) + .06*em
                    tips.append((a*x+c*y+e, b*x+d*y+f, em))
    if len(tips) != 16:
        raise ValueError(("expected four CMEX braces", tips))
    for i, mark in enumerate(marks):
        left, y, em = tips[4*i]
        right = tips[4*i+3][0] + .45*em
        x0, y0, x1, _, _, y1, _, _ = map(float, mark.get("quad").split())
        if max(abs(x0-left), abs(x1-right)) > .1 or not y0 <= y <= y1:
            raise ValueError(("brace selection", mark.attrib, left, right, y))

    # At 12 pixels/bp the short tips are large enough to compare without
    # glyph hinting moving the baseline by a significant part of a stroke.
    scale = 12

    def crops(name):
        gray = run(root, "mutool", "draw", "-q", "-r", str(72*scale), "-F", "pgm", "-o", "-", name, "1")
        magic, dims, maximum, data = gray.split(b"\n", 3)
        width, height = map(int, dims.split())
        if magic != b"P5" or maximum != b"255" or len(data) != width*height:
            raise ValueError("expected a grayscale PGM")
        for i in range(0, len(tips), 4):
            x, y, em = tips[i]
            right = tips[i+3][0] + .45*em
            if name == "native.pdf":
                # The mirrored paths must meet without a hole at the cusp.
                side = 1 if marks[i//4].get("c") == "⏟" else -1
                mid = int((y+side*.22*em)*scale)*width + int((x+right)*scale/2)
                if data[mid] > 128:
                    raise ValueError(("hollow brace", i, data[mid]))
            # Check the curves separately so that a long matching rule
            # cannot hide missing or stretched tips.
            for start, end in [(x-.04*em, x+.45*em), (x+.45*em, right-.45*em),
                               (right-.45*em, right+.04*em)]:
                lo, hi = round(start*scale), round(end*scale)
                yield b"".join(data[j*width+lo:j*width+hi]
                               for j in range(round((y-.29*em)*scale), round((y+.29*em)*scale)))

    for i, (ref, actual) in enumerate(zip(crops("original.pdf"), crops("native.pdf"))):
        ink = sum(255-v for v in ref)
        error = sum(abs(x-y) for x, y in zip(ref, actual))
        if not ink or error > .15*ink:
            raise ValueError(("brace ink", i, error, ink))


def check_norm_spacing(root, tool):
    # The three TeX spellings have different atom classes. Check the
    # original class as well as the positions after both print paths.
    cases = [
        (r"\nK{\cdot}", "nK(dot)"),
        (r"\|\cdot\|_{K,E}", "|| dot ||_(K,E)"),
        (r"\sum_i\|x_i\|^2", "sum_i || x_i ||^2"),
        (r"\sum_i\lVert x_i\rVert^2", "sum_i fixed(|| x_i ||)^2"),
        (r"\sum_i\left\|x_i\right\|^2", "sum_i lr(|| x_i ||)^2"),
        (r"\mathbb E[\|T\|^2;\,b\|T\|>u]", "bb(E)[|| T ||^2;thin b || T ||>u]"),
        # Compare widths between the same two Japanese glyphs. The two
        # PDF backends encode the norm bars with different Unicode values.
        (r"\|r-c\|", "||r-c||"),
        (r"\|\sqrt A\|\le B", "|| sqrt(A) ||<= B"),
        (r"\left|\sqrt A\right|\le B", "lr(| sqrt(A) |)<= B"),
        (r"\left|\sqrt A\right|\le B", "abs(sqrt(A))<= B"),
        (r"\left|\sqrt A\right|\le |B|", "|sqrt(A)|<= |B|"),
        (r"A\le|\sqrt B|", "A<= |sqrt(B)|"),
        (r"A\le\left|\sqrt B\right|", "A<= lr(| sqrt(B) |)"),
        (r"|A|\le\left|\sqrt B\right|", "|A|<= |sqrt(B)|"),
        (r"|\sqrt A|\le|B|\le C", "|sqrt(A)|<= |B|<= C"),
        (r"|A|\le|\sqrt B|\le C", "|A|<= |sqrt(B)|<= C"),
        (r"\operatorname{Ent}(x)", 'op("Ent")(x)'),
        (r"\mathrm{Sep}(Y)", "upright(Sep)(Y)"),
        (r"t\mathrm{sin}(x)", "t upright(sin)(x)"),
        (r"\mathrm{F}_i", "upright(F)_i"),
        (r"X_{\mathrm{row}}\mathrm{fi}", "X_(upright(row)) upright(fi)"),
        (r"x\operatorname{Ent}(y)", r"x \Ent;(y)"),
        (r"\max_i|\operatorname{Ent}(x)-\operatorname{Ent}(y)|",
         r'limits("max")_i|\Ent;(x)-\Ent;(y)|'),
        (r"\log\bigl(2x\bigr)", 'op("log") big(paren.l) 2x big(paren.r)'),
        (r"\log\bigl(-x\bigr)", 'op("log") big(paren.l) -x big(paren.r)'),
        (r"x\Bigm|y", "x Big(mid) y"),
        (r"x\Big|y", "x Big(bar) y"),
        (r"|\Gamma(f_v)-q(v)|", "|Gamma (f_v)-q(v)|"),
        (r"t\operatorname{Ent}_m(x)", r"t \Ent;_m (x)"),
        (r"\operatorname{Var}(x)", 'op("Var")(x)'),
        (r"\operatorname*{ess\,sup}_m f_m", 'limits("ess sup")_m f_m'),
        (r"\operatorname{arg\,min}(x)", 'op("arg min")(x)'),
        (r"(A)\text{は条件}1", '(A)"は条件"1'),
        (r"A\text{ はBorelで }B", 'A" はBorelで "B'),
        (r"A=\text{条件}", 'A="条件"'),
        (r"\pi\text{で}\pi", 'pi "で" pi'),
        (r"\{r\text{となる}\}", 'fixed(brace.l r"となる" brace.r)'),
        (r"\{X\text{ はmm空間}\}", 'fixed(brace.l X" はmm空間" brace.r)'),
        (r"A\quad\text{条件}\quad B", 'A quad "条件" quad B'),
    ]
    tex = TEX.replace("right=102mm", "right=25mm").replace("@", "0")
    tex = tex.replace(r"\begin{document}", r"""\usepackage{amsmath,amssymb}
\newcommand{\nK}[1]{\|#1\|_{K,E}}
\begin{document}""")
    yu = YU.replace("width=83", "width=160").replace("@", "0").replace("jsarticle(", r"""my nK arg = '$|| \arg; ||_(K,E)$
my Ent = '$op("Ent")$
jsarticle(""")
    def lines(seq):
        return "\n\n".join("始$ " + s + " $終" for s in seq)

    # Keep all vertical anchors on page one as the width cases grow.
    original = r"""

前。

甲$|\sqrt A-\sqrt B|\le\sqrt{|A-B|}$乙
\[
\|F-T_\rho F\|_2^2=\sum_{d\ge1}(1-\rho^d)^2\|F_d\|_2^2 \le (1-\rho)\Lambda.
\]
後。
"""

    original += "\n" + lines(x for x, _ in cases)
    source = r"""

前。

甲$ |sqrt(A)-sqrt(B)|<= sqrt(|A-B|) $乙

$$ || F-T_rho F ||_2^2=sum_(d>=1)(1-rho^d)^2 || F_d ||_2^2 <= (1-rho) Lambda. $$

後。
"""
    source += "\n" + lines(y for _, y in cases)
    (root / "original.tex").write_text(tex.replace("BODY", original), encoding="utf8")
    (root / "article.yu").write_text(yu.replace("BODY", source), encoding="utf8")
    run(root, tool, "article.yu", "-o", "native.pdf")
    run(root, tool, "article.yu", "-o", "export.tex")
    out = (root / "export.tex").read_text(encoding="utf8")
    for pattern in (r"\Vert \cdot \Vert", r"\sum_{i} \Vert", r"\sum_{i} \lVert",
                    r"\sum_{i} \left\|",
                    r"x \Bigm| y", r"x \Big| y", r"t \operatorname{Ent}_{m}",
                    r"\operatorname*{ess\,sup}", r"\operatorname{arg\,min}"):
        if pattern not in out:
            raise ValueError((pattern, out[-650:]))
    for name in ("original", "export"):
        run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", name + ".tex")
        run(root, "dvipdfmx", "-q", name + ".dvi")

    def measurements(name):
        text = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name + ".pdf")
        chars = list(ET.fromstring(text).iter("char"))
        def at(ch, axis):
            return [float(c.get(axis)) for c in chars if c.get("c") == ch]
        widths = [b - a for a, b in zip(at("始", "x"), at("終", "x"))]
        height = at("後", "y")[0] - at("前", "y")[0]
        if len(widths) != len(cases) or widths[2] - widths[3] < 1.5:
            raise ValueError((name, widths))
        # A tall opening pair pushes down the formula and the next line.
        return widths + [height, at("乙", "x")[0] - at("甲", "x")[0],
                         at("甲", "y")[0] - at("前", "y")[0]]
    expected = measurements("original")
    for name in ("native", "export"):
        actual = measurements(name)
        if any(abs(a - b) > .05 for a, b in zip(actual, expected)):
            raise ValueError((name, expected, actual))


def check_statement_counter(root, tool):
    # A theorem and a differently named proposition share the sequence.
    # Neither an unrelated example nor the next section owns the displays.
    body = YU.split("jsarticle(")[0] + r"""my claim = newtheorem("命題", "claims", "document")
my result = newtheorem("定理", "claims", "document")
my sampleitem = newtheorem("例", "other", "document")
jsarticle(equations="claims", manuscript::get())
...

\counter_prefix("claims", "Ex")

\ref_name("claims", "項目")

\ref_name("equation", "式")

先に$ \eqnum("four") $と\Cref:second;と\Cref:four;。

\claim(ref="first"):
    最初。

$$:one
x = 1
$$

\sampleitem:
    独立。

$$:two
x = 2
$$

\result(ref="second"):
    結論。

$$:three
y = 3
$$

#:nextsec 別節

$$:four
y = 4
$$

項目\number_ref:first;と式\paren_ref:two;。
"""
    for inserted, n in ((False, 2), (True, 3)):
        yu = body
        if inserted:
            yu = yu.replace(r"\result(ref", "\\claim:\n    追加。\n\n\\result(ref")
        (root / "article.yu").write_text(yu, encoding="utf8")
        run(root, tool, "article.yu", "-o", "native.pdf")
        run(root, tool, "article.yu", "-o", "export.tex")
        for _ in range(2):
            run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "export.tex")
        run(root, "dvipdfmx", "-q", "export.dvi")
        for name in ("native.pdf", "export.pdf"):
            text = "".join(line for _, _, line in rows(root, name))
            for token in (f"先に(Ex{n}.2)と項目Ex{n}と式(Ex{n}.2)", "命題Ex1",
                          "x=1(Ex1.1)", "例1", "x=2(Ex1.2)", f"定理Ex{n}",
                          f"y=3(Ex{n}.1)", f"y=4(Ex{n}.2)", "項目Ex1と式(Ex1.2)"):
                if token not in text:
                    raise ValueError((name, token, text))


def check_appendix_heading(root, tool):
    tex = r"""\documentclass[uplatex,dvipdfmx]{jsarticle}
\usepackage[margin=25mm]{geometry}
\usepackage{amsmath,amsthm}
\newtheorem{lemma}{補題}[section]
\numberwithin{equation}{section}
\makeatletter
\let\savedApp\appendix
\renewcommand{\appendix}{\savedApp
    \gdef\thesection{\@Alph\c@section}%
    \gdef\@seccntformat##1{\expandafter\ifx\csname ##1\endcsname\section 付録\fi\csname the##1\endcsname\quad}}
\makeatother
\begin{document}
\section{本文}\label{body}
付録\ref{aa}と\ref{bb}。補題\ref{al}。第\ref{body}節。
\appendix
\section{計算}\label{aa}
\subsection{細部}\label{sub}
\begin{lemma}\label{al}主張。番号は\ref{aa}と\ref{sub}。\end{lemma}
\section{補足}\label{bb}
\begin{lemma}\label{bl}次。補題\ref{bl}。\end{lemma}
\end{document}
"""
    yu = YU.split("jsarticle(")[0] + r"""my lemma = newtheorem("補題", "lemma", "section")
jsarticle(margin=25, manuscript::get())
...
#:body 本文

付録\number_ref:aa;と\number_ref:bb;。補題\number_ref:al;。第\number_ref:body;節。

\appendix(heading_only=true, "ja")

#:aa 計算

##:sub 細部

\lemma(ref="al"):
    主張。番号は\number_ref:aa;と\number_ref:sub;。

#:bb 補足

\lemma(ref="bl"):
    次。補題\number_ref:bl;。
"""
    (root / "article.yu").write_text(yu, encoding="utf8")
    (root / "original.tex").write_text(tex, encoding="utf8")
    run(root, tool, "article.yu", "-o", "native.pdf")
    run(root, tool, "article.yu", "-o", "export.tex")
    for name in ("original", "export"):
        for _ in range(2):
            run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", name + ".tex")
        run(root, "dvipdfmx", "-q", name + ".dvi")
        aux = (root / (name + ".aux")).read_text(encoding="utf8")
        for key, value in (("aa", "A"), ("bb", "B"), ("sub", "A.1"), ("al", "A.1"), ("bl", "B.1")):
            if "\\newlabel{" + key + "}{{" + value + "}" not in aux:
                raise ValueError((name, key, aux[-650:]))
    for name in ("original", "native", "export"):
        body = [s for _, _, s in rows(root, name + ".pdf")]
        for line in ("付録AとB。補題A.1。第1節。", "付録A計算", "A.1細部",
                     "補題A.1.主張。番号はAとA.1。", "付録B補足", "補題B.1.次。補題B.1。"):
            if line not in body:
                raise ValueError((name, line, body))


def check_upright_text(root, tool):
    # The width of each pair distinguishes italic, upright, bold and
    # sans. Include textnormal as a control and check the closing scope.
    yu, tex = inline_article(155)
    body = (r"\textit{AB \textup{CD} EF} \textbf{\textup{GH} \textnormal{IJ}} "
            r"\textsf{\textup{KL}} \textbf{\textit{\textup{MN}}} \textsf{\textit{\textup{OP}}} "
            r"\textbf{\emph{\textup{QR}}} Z")
    markup = body.replace("textbf", "strong").replace("textsf", "sans_serif")
    manuscript = yu + markup.replace("{", "[").replace("}", "]")
    compare_math_anchors(root, tool, manuscript, tex + body + r"\end{document}",
                         list("ABCDEFGHIJKLMNOPQRZ"), .06)
    run(root, tool, "article.yu", "-o", "export.tex")
    exported = (root / "export.tex").read_text(encoding="utf8")
    if body not in " ".join(exported.split()):
        raise ValueError(exported)


def check_japanese_emphasis(root, tool):
    # pLaTeX's \em selects a family for Japanese independently of
    # Latin italics. \textit changes just the Latin shape. The inner
    # \em restores both families, including in a single mixed word.
    tex = TEX.replace("@", "0").replace("BODY", r"前\emph{甲x乙}次\textit{丙y丁}後\emph{戊\emph{己z}庚}文")
    yu = YU.replace("@", "0").replace("BODY", r"前\emph[甲x乙]次\textit[丙y丁]後\emph[戊\emph[己z]庚]文")
    a, _, result = typeset(root, tool, yu, tex)
    if r"\emph{甲x乙}次\textit{丙y丁}" not in result or r"\emph{戊\emph{己z}庚}" not in result:
        raise ValueError(result[-600:])
    check_export_rows(root, a)

    def positions(pdf):
        data = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        glyphs = {}
        for font in ET.fromstring(data).iter("font"):
            face = font.get("name")
            for c in font.iter("char"):
                ch = c.get("c")
                if ch in "前甲x乙次丙y丁後戊己z庚文":
                    gothic = "Goth" in face
                    italic = "Italic" in face or "CMTI" in face
                    if gothic != (ch in "甲乙戊庚") or italic != (ch in "xy"):
                        raise ValueError((pdf, ch, face))
                    glyphs[ch] = float(c.get("x"))
        if set(glyphs) != set("前甲x乙次丙y丁後戊己z庚文"):
            raise ValueError((pdf, glyphs))
        return glyphs

    expected = positions("original.pdf")
    for pdf in ("native.pdf", "export.pdf"):
        got = positions(pdf)
        if any(abs(got[c] - x) > .05 for c, x in expected.items()):
            raise ValueError((pdf, expected, got))


def check_emphasis_break(root, tool):
    # The explicit correction for the italic d fits inside the second
    # line of prose. At the end of the first it would move the whole
    # English word onto the next line.
    prefix = "この条件が成立する場合に対象とする圏が常に"
    body = prefix + r"\emph{groupoid}であると仮定する。" + "\n\n" + r"圏が\emph{groupoid}である。"
    tex = TEX.replace("@", "0").replace("BODY", body)
    yu = YU.replace("@", "0").replace("BODY", body.replace("{", "[").replace("}", "]"))
    rows_tex, _, _ = typeset(root, tool, yu, tex)
    if not rows_tex[0][2].endswith("groupoid"):
        raise ValueError(rows_tex)
    check_export_rows(root, rows_tex)


def check_section_sign(root, tool):
    # The Latin sign and a literal Japanese section mark share Unicode
    # but use different fonts, advances, and inter-script glue.
    tex = TEX.replace("@", "0").replace(r"\begin{document}", r"\begin{document}\pagestyle{empty}")
    tex = tex.replace("BODY", r"""\section*{\S4. Examples}
See \S4 and \S{}a. Keep §6.""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", r"""\section_title[\section_sign;4. Examples]

See \section_sign;4 and \section_sign;a. Keep §6.""")
    a, _, result = typeset(root, tool, yu, tex)
    if r"\section*{\S4. Examples}" not in result or r"See \S4 and \S{}a. Keep §6." not in result:
        raise ValueError(result[-600:])
    check_export_rows(root, a)

    def positions(pdf):
        data = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        return [float(c.get("x")) for c in ET.fromstring(data).iter("char") if c.get("c") in "§46"]
    wanted = positions("original.pdf")
    for pdf in ("native.pdf", "export.pdf"):
        got = positions(pdf)
        if len(wanted) != 7 or len(got) != 7 or any(abs(x - y) > .08 for x, y in zip(wanted, got)):
            raise ValueError((pdf, wanted, got))


def check_js_punctuation_bearings(root, tool):
    # The JFM supplies a half-zw or quarter-zw bearing where Japanese
    # punctuation meets ASCII. Ordinary text still follows xspcode.
    body = "文，[A]．[B]「例」-終\n\n文；[C]・[D]。終\n\n文[A]語-語"
    tex = TEX.replace("@", "0").replace("BODY", "\\pagestyle{empty}\n" + body)
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    original, _, _ = typeset(root, tool, yu.replace("BODY", body), tex)
    check_export_rows(root, original)
    expected = ptex_positions(root, "original.pdf")
    for pdf in ("native.pdf", "export.pdf"):
        for i, (x, u) in enumerate(zip(expected, ptex_positions(root, pdf), strict=True)):
            if abs(x - u) > .04:
                raise ValueError((pdf, i, x, u))


def check_js_text_arrows(root, tool):
    # jsclasses puts xkanjiskip on both sides of a Japanese arrow
    # between Latin parentheses. The same shape in math stays a relation.
    signs = "←↑→↓↔↖↗↘↙⇐⇒⇔"
    body = "\n\n".join("(x)" + c + "(y)" for c in signs)
    tex = TEX.replace("@", "0").replace(r"\begin{document}", r"""\usepackage{amsmath}
\usepackage[haranoaji,noalphabet]{pxchfon}
\begin{document}\pagestyle{empty}""")
    tex = tex.replace("BODY", body + "\n\n" + r"同値⇒条件 $P\Rightarrow Q$ と $P\implies Q$。")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", body + "\n\n" + "同値⇒条件 $ P => Q $ と $ P implies Q $。")
    original, _, exported = typeset(root, tool, yu, tex)
    for part in [*["(x)" + c + "(y)" for c in signs], "同値⇒条件", r"\Rightarrow", r"\implies"]:
        if part not in exported:
            raise ValueError((part, exported[-800:]))
    check_export_rows(root, original)

    def positions(pdf):
        data = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        return [(c.get("c"), float(c.get("x"))) for c in ET.fromstring(data).iter("char")
                if c.get("c") in signs + "y"]

    expected = positions("original.pdf")
    if len(expected) != 2 * len(signs) + 3:
        raise ValueError(expected)
    for pdf in ("native.pdf", "export.pdf"):
        for (c, x), (d, u) in zip(expected, positions(pdf), strict=True):
            if c != d or abs(x - u) > .08:
                raise ValueError((pdf, c, x, d, u))


def check_js_dash_breaks(root, tool):
    # With 40 ideographs a dash lands at the margin. TeX can break
    # after the ligature, never before it. A break just before the
    # final line costs more than stretching the Japanese glue.
    prefix = "甲" * 40
    body = prefix + "Rose--Maryを使う。\n\n" + prefix + "Alpha---Betaを使う。"
    tex = r"""\documentclass[uplatex,dvipdfmx,11pt]{jsarticle}
\usepackage{amsmath}
\begin{document}
\pagestyle{empty}
BODY
\end{document}
""".replace("BODY", body)
    yu = YU.replace("margin=25, width=83,", 'size=11, folio="none",')
    original, _, _ = typeset(root, tool, yu.replace("@", "0").replace("BODY", body), tex)
    if [line for _, _, line in original] != [prefix, "Rose–Maryを使う。", prefix, "Alpha—Betaを使う。"]:
        raise ValueError(original)
    check_export_rows(root, original)


def check_js_slash_breaks(root, tool):
    # The whole compound fits at one width. With one more ideograph
    # the entire word moves to the next line, never just the suffix.
    word = "Right/Left"
    body = "\n\n".join("甲" * n + word + "を使う。" for n in (38, 39))
    tex = HEAD_LIST_TEX.split("上の結果")[0] + body + r"\end{document}"
    yu = HEAD_LIST_YU.split("上の結果")[0] + body + "\n"
    original, _, _ = typeset(root, tool, yu, tex)
    if [s.lstrip("甲") for _, _, s in original] != [word, "を使う。", "", word + "を使う。"]:
        raise ValueError(original)
    check_export_rows(root, original)


def check_js_hyphen_before_kanji(root, tool):
    # With the same prefix, pTeX breaks after the hyphen before a
    # kanji but moves an entire Latin compound to the next line.
    body = "\n\n".join("甲" * 40 + word + "について考える。"
                        for word in ("mm-空間", "$ U(1) $-不変性", "mm-space"))
    tex = HEAD_LIST_TEX.split("上の結果")[0] + body + r"\end{document}"
    yu = HEAD_LIST_YU.split("上の結果")[0] + body + "\n"
    original, _, _ = typeset(root, tool, yu, tex, literal_hyphens=True)
    if [s.lstrip("甲") for _, _, s in original] != [
            "mm-", "空間について考える。", "U(1)-", "不変性について考える。",
            "", "mm-spaceについて考える。"]:
        raise ValueError(original)
    check_export_rows(root, original)


def check_js_font_and_color_breaks(root, tool):
    # A zero italic correction at the end of Japanese emphasis
    # prevents a cut. A colour special after a full stop can instead
    # introduce a cut before the penalty that protects the proof mark.
    prefix = "有限集合の上で定義された関数の値を小さい順に並べて最初と最後の項の差を求めると次の"
    proof = "実際に同じ手順を有限回繰り返すことで最初に与えられた条件が保たれるので結論を得る。"
    tex = HEAD_LIST_TEX.split("上の結果")[0].replace("amsmath,", "xcolor,amsmath,")
    yu = HEAD_LIST_YU.split("上の結果")[0].replace(
        "jsarticle(", 'my proof = newproof "Proof"\nmy blue = textcolor(0, 0, 255)\njsarticle(')
    for a, b in [(r"\emph{評価}", r"\emph[評価]"), ("評価", "評価")]:
        tex += prefix + a + "が得られる。\n\n"
        yu += prefix + b + "が得られる。\n\n"
    for a, b in [(proof, proof), (r"\textcolor{blue}{" + proof + "}", r"\blue[" + proof + "]")]:
        tex += r"\begin{proof}" + a + "\\end{proof}\n"
        yu += "\\proof:\n    " + b + "\n\n"
    original, _, _ = typeset(root, tool, yu, tex + "\\end{document}\n")
    if [s[-2:] for _, _, s in original] != ["の評", "る。", "評価", "る。", "を得", "る。", "る。"]:
        raise ValueError(original)


def check_js_section_break(root, tool):
    # Literal § occupies a full Japanese cell. Only its xkanjiskip
    # before the number is breakable. The Latin \S stays with 2.1.
    prefix = "甲" * 42
    number = "2.1を使う。"
    def body(sign):
        return prefix + "§" + number + "\n\n" + prefix + sign + number + "\n"
    tex = HEAD_LIST_TEX.split("上の結果")[0] + body(r"\S") + r"\end{document}"
    yu = HEAD_LIST_YU.split("上の結果")[0] + body(r"\section_sign;")
    original, _, _ = typeset(root, tool, yu, tex)
    if [line for _, _, line in original] != [prefix + "§", number, prefix, "§" + number]:
        raise ValueError(original)


def check_ja_dash(root, tool):
    tex = TEX.replace("@", "0").replace("BODY", r"""\pagestyle{empty}
\section*{A–B}
1–2 and 3--4 and 5--6.

See \S7–8 and §9.""")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    yu = yu.replace("BODY", r"""\section_title[A\ja_dash;B]

1\ja_dash;2 and 3--4 and 5–6.

See \section_sign;7\ja_dash;8 and §9.""")
    a, _, result = typeset(root, tool, yu, tex)
    for part in (r"\section*{A–B}", "1–2 and 3--4 and 5--6.", r"\S7–8 and §9."):
        if part not in result:
            raise ValueError(result[-600:])
    check_export_rows(root, a)

    def positions(pdf):
        data = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        return [float(c.get("x")) for c in ET.fromstring(data).iter("char") if c.get("c") in "B24689"]
    expected = positions("original.pdf")
    for pdf in ("native.pdf", "export.pdf"):
        actual = positions(pdf)
        if len(expected) != 6 or len(actual) != 6 or any(abs(x - y) > .12 for x, y in zip(expected, actual)):
            raise ValueError((pdf, expected, actual))


def check_lua_description(root, tool):
    yu = YU.replace("jsarticle(", "ltjsarticle(").replace("@", "0").replace("BODY", r"""
\itemize(spacing=0):
    - 項目。

\description:
    - \term[例] 項目の説明。

    - \term[Term] Meaning.
""")
    (root / "article.yu").write_text(yu, encoding="utf8")
    run(root, tool, "article.yu", "-o", "export.tex")
    tex = (root / "export.tex").read_text(encoding="utf8")
    if r"\setlist[description,1]{labelsep=1\zw}" not in tex or r"\item[例]" not in tex:
        raise ValueError(tex)
    if (shutil.which("lualatex") and shutil.which("kpsewhich")
            and subprocess.run(["kpsewhich", "ltjsarticle.cls"], stdout=subprocess.DEVNULL).returncode == 0):
        run(root, "lualatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "export.tex")


def check_xetex_spaces(root, tool):
    if not shutil.which("xelatex"):
        return
    # XeTeX derives interword glue from the selected OpenType face.
    # An uppercase initial suppresses the extra sentence space.
    sentence = "Alpha. Beta, C. Delta! Echo? Form: Gold."
    heading = "Run-in heading with text."
    source = YU.split("jsarticle(")[0] + """xearticle(size=10, stock="a4", margin=23, english=true, manuscript::get())
...
""" + r"\paragraph_title[" + heading + "] " + sentence
    (root / "article.yu").write_text(source, encoding="utf8")
    original = r"""\documentclass[10pt,a4paper]{article}
\usepackage[margin=23mm]{geometry}
\usepackage{fontspec}
\begin{document}
\pagestyle{empty}
""" + r"\paragraph{" + heading + "} " + sentence + "\n" + r"\end{document}"
    (root / "original.tex").write_text(original, encoding="utf8")
    run(root, "xelatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "original.tex")
    run(root, tool, "article.yu", "-o", "native.pdf")

    def positions(pdf):
        data = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        pos = [float(c.get("x")) for c in ET.fromstring(data).iter("char") if c.get("c").isupper()]
        return [x - pos[0] for x in pos]

    expected = positions("original.pdf")
    actual = positions("native.pdf")
    if len(expected) != 8 or len(actual) != 8 or any(abs(x - y) > .04 for x, y in zip(actual, expected)):
        raise ValueError((expected, actual))


def check_lua_typewriter(root, tool):
    if not (shutil.which("lualatex") and shutil.which("kpsewhich")
            and subprocess.run(["kpsewhich", "ltjsarticle.cls"], stdout=subprocess.DEVNULL).returncode == 0):
        return
    # LuaTeX inserts an explicit discretionary at the printed hyphen.
    # It may end a line, but cannot end a page with brokenpenalty=10000.
    body = "はじめに。\n\n" * 8 + r"""照合の手順をまとめて\typewriter("data/paragraph-section-preview/output")にある。この原稿で位置を確かめる。"""
    source = YU.replace("jsarticle(", 'ltjsarticle(folio="none", height=50.2, club_penalty=0, ')
    source = source.replace("@", "1").replace("width=83", "width=67").replace("BODY", body)
    for penalty, page in ((10000, 1), (0, 0)):
        paper = source.replace("ltjsarticle(", f"ltjsarticle(broken_penalty={penalty}, ")
        (root / "article.yu").write_text(paper, encoding="utf8")
        run(root, tool, "article.yu", "-o", "native.pdf")
        run(root, tool, "article.yu", "-o", "export.tex")
        run(root, "lualatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "export.tex")
        expected, actual = (rows(root, name) for name in ("export.pdf", "native.pdf"))
        if len(expected) != 11 or expected[8][0] != page or not expected[8][2].endswith("paragraph-"):
            raise ValueError(expected)
        if len(expected) != len(actual) or any(
                a != b or abs(y - v) > .04 or s != t
                for (a, y, s), (b, v, t) in zip(expected, actual)):
            raise ValueError((expected, actual))


def check_colored_opening(root, tool):
    # Starting a paragraph with \textcolor forces horizontal mode before
    # jsclasses can remove the leading half-width on the opening bracket.
    note = "（位置を確かめる。前 → 後の順。）"
    tex = TEX.replace("@", "0").replace(r"\begin{document}", "\\usepackage{xcolor}\n\\begin{document}")
    tex = tex.replace("BODY", r"{\color{blue}" + note + "}\n\n本文。")
    yu = YU.replace("@", "0").replace("BODY", r"\textcolor(0,0,255)[" + note + "]\n\n本文。")
    a, _, source = typeset(root, tool, yu, tex)
    if r"{\color[RGB]{0,0,255}" + note + "}" not in source:
        raise ValueError(source)
    check_export_rows(root, a)

    def openings(name):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name)
        return [float(ch.get("x")) for ch in ET.fromstring(xml).iter("char") if ch.get("c") == "（"]

    x, = openings("original.pdf")
    for name in ["native.pdf", "export.pdf"]:
        actual, = openings(name)
        if abs(actual - x) > .12:
            raise ValueError((name, x, actual))


def check_ragged_heading(root, tool):
    # A single line would have to squeeze the bearings around punctuation.
    # jsarticle sets \part with a stretchable right margin.
    tex = TEX.replace("@", "0").replace("10pt", "11pt")
    tex = tex.replace("left=25mm,right=102mm,top=25mm,bottom=25mm", "truedimen,margin=23mm")
    tex = tex.replace("BODY", r"""\part*{資料\quad 証明の要点（実験R1--R3，図を用いる場合）}
本文。""")
    yu = YU.replace("@", "0").replace("margin=25, width=83", "size=11, margin=25.185")
    yu = yu.replace("BODY", r"""\part_title[資料\quad()証明の要点（実験R1–R3，図を用いる場合）]

本文。""")
    a, b, _ = typeset(root, tool, yu, tex)
    if len(a) != 3:
        raise ValueError((a, b))


def check_js_bibliography_advances(root, tool):
    # Compare the last letters on a Latin-only line. Dvipdfmx keeps
    # fractional TFM advances for the DVI pen but truncates Type 1 widths.
    for size in (10, 11):
        text = "A. Writer. Metric spaces and invariant measures in probability theory. Z"
        prose = "B. Young. Geometry and probability on compact metric spaces. Q"
        tex = rf"""\documentclass[uplatex,dvipdfmx,{size}pt]{{jsarticle}}
\begin{{document}}
{prose}
\begin{{thebibliography}}{{1}}
\bibitem{{a}} {text}
\end{{thebibliography}}
\end{{document}}
"""
        yu = YU.split("jsarticle(")[0] + rf"""jsarticle(size={size}, manuscript::get())
...
{prose}

\reference_section(widest="1", "参考文献"):
    \bibitem("a", "1"){text}
"""
        compare_math_anchors(root, tool, yu, tex, list("BYGQAWMZ"), .06)


def check_bibliography_margin(root, tool):
    # \labelwidth follows the author's sample, even if a later number
    # takes more space. Both a short and a wide label wrap here.
    tex_items, yu_items = [], []
    for i in range(1, 11):
        text = "文献" + ("甲" * 27 if i in (1, 10) else "乙") + "。"
        tex_items.append(rf"\bibitem{{k{i}}}{text}")
        yu_items.append(rf'    \bibitem("k{i}", "{i}"){text}')
    tex = TEX.replace("@", "0").replace("BODY", "\\begin{thebibliography}{9}\n"
            + "\n".join(tex_items) + "\n\\end{thebibliography}")
    yu = YU.replace("@", "0").replace("BODY", '\\reference_section(widest="9", "参考文献"):\n'
            + "\n\n".join(yu_items))
    _, _, exported = typeset(root, tool, yu, tex)
    if r"\begin{thebibliography}{9}" not in exported:
        raise ValueError("the bibliography sample changed")
    def positions(doc):
        tree = ET.fromstring(run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", doc))
        return [float(c.get("x")) for c in tree.iter("char") if c.get("c") == "文"]
    expected, actual = positions("original.pdf"), positions("native.pdf")
    if len(expected) != 11 or any(abs(x-y) > 0.12 for x, y in zip(expected, actual, strict=True)):
        raise ValueError((expected, actual))


def check_sketch(root, tool, size, scale):
    # jsclasses already magnifies the exported coordinates and the line
    # width. A second magnification makes the 4 cm leg 4.8 cm at 12 pt.
    tex = rf"""\documentclass[uplatex,dvipdfmx,{size}pt]{{jsarticle}}
\usepackage{{tikz}}
\begin{{document}}
図形を描く。

\begin{{figure}}[htbp]\centering
\begin{{tikzpicture}}
\draw (0,0) -- (4,0);
\draw (0,0) -- (0,3);
\end{{tikzpicture}}
\caption{{直角を挟む辺}}
\end{{figure}}
\end{{document}}
"""
    yu = (r"use std::mark::sketch::{*, sketch, segment}" + "\n"
          + YU.split("jsarticle(")[0] + rf"""jsarticle(size={size}, manuscript::get())
...
図形を描く。

\figure_block(place="htbp"):
    \sketch(scale={scale}):
        \segment((0, 0), (4, 0))

        \segment((0, 0), (0, 3))

    \figcaption:
        直角を挟む辺
""")
    (root / "original.tex").write_text(tex, encoding="utf8")
    (root / "article.yu").write_text(yu, encoding="utf8")
    for name in ("native.pdf", "export.tex"):
        run(root, tool, "article.yu", "-o", name)
    source = (root / "export.tex").read_text(encoding="utf8")
    if r"\draw (0,0) -- (4,0);" not in source or r"\draw (0,0) -- (0,3);" not in source:
        raise ValueError(("expected editable centimetre coordinates", source))
    for name in ("original", "export"):
        run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", name + ".tex")
        run(root, "dvipdfmx", "-q", name + ".dvi")

    def drawing(name):
        trace = run(root, "mutool", "draw", "-q", "-F", "trace", "-o", "-", name, "1")
        values = []
        for path in ET.fromstring(trace).iter("stroke_path"):
            a, b, c, d, e, f = map(float, path.get("transform").split())
            for point in path:
                x, y = float(point.get("x")), float(point.get("y"))
                values.extend([a*x + c*y + e, b*x + d*y + f])
            values.append(abs(d) * float(path.get("linewidth")))
        return values

    expected = drawing("original.pdf")
    for name in ("native.pdf", "export.pdf"):
        got = drawing(name)
        if len(expected) != 10 or len(got) != 10 or any(abs(x-y) > .05 for x, y in zip(expected, got)):
            raise ValueError((size, name, expected, got))


def check_centered_sketch(root, tool):
    # Centering the drawing must not turn its labels into a vertical stack
    # or discard the path. Exercise the unlabelled anchor in the other pane.
    yu = (r"use std::mark::sketch::{*, sketch, segment, pin}" + "\n"
          + YU.split("jsarticle(")[0] + r"""jsarticle(folio="none", manuscript::get())
...

\my left_pane:
    \center:
        \sketch:
            \segment((0, 0), (2, 0))

\minipages(widths=(0.4, 0.5), align = "center", left_pane):
    \center:
        \sketch(x=0.5, y=0.4):
            \segment((0, 0), (6, 0))

            \pin(side="above", (1, 0))[甲]

            \pin(side="above", (5, 0))[乙]
""")
    (root / "centered.yu").write_text(yu, encoding="utf8")
    run(root, tool, "centered.yu", "-o", "centered.pdf")
    labels = rows(root, "centered.pdf")
    if [s for _, _, s in labels] != ["甲乙"]:
        raise ValueError(labels)
    trace = run(root, "mutool", "draw", "-q", "-F", "trace", "-o", "-", "centered.pdf")
    widths = []
    for path in ET.fromstring(trace).iter("stroke_path"):
        a, _, c, _, e, _ = map(float, path.get("transform").split())
        ends = [a*float(p.get("x")) + c*float(p.get("y")) + e for p in path]
        widths.append(round((max(ends) - min(ends))*2.54/72, 2))
    if sorted(widths) != [2, 3]:
        raise ValueError(widths)


def check_arrays(root, tool, inline):
    # jsclasses keeps its 16pt text pitch inside inline math, but uses
    # 12pt in everydisplay. The same array has different row heights.
    tex = TEX.replace("@", "0").replace(
        r"\begin{document}", r"\usepackage{amsmath}\begin{document}\pagestyle{empty}")
    yu = YU.replace("@", "0").replace("width=83,", 'width=83, folio="none",')
    original, manuscript = [], []
    for example, formula in [
        (r"\begin{array}{c|c}1&2\\\hline 3&4\\5&6\\7&8\end{array}",
         'array("c|c"; 1 & 2; hline; 3 & 4; 5 & 6; 7 & 8)'),
        (r"\begin{aligned}a&=1\\b&=2\\c&=3\end{aligned}",
         "aligned(a & = 1; b & = 2; c & = 3)"),
        (r"\begin{matrix}1&2\\3&4\\5&6\end{matrix}", "matrix(1,2;3,4;5,6)"),
    ]:
        if inline:
            original.append("結果は$" + example + "$と表せる。")
            manuscript.append("結果は$ " + formula + " $と表せる。")
        else:
            original.append("次を計算する。\n\\[" + example + "\\]\nこれでよい。")
            manuscript.append("次を計算する。\n\n$$ " + formula + " $$\n\nこれでよい。")
    typeset(root, tool, yu.replace("BODY", "\n\n".join(manuscript)),
            tex.replace("BODY", "\n\n".join(original)))


def colon_positions(root, name):
    xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name + ".pdf")
    return [(c, float(ch.get("x"))) for ch in ET.fromstring(xml).iter("char")
            if (c := unicodedata.normalize("NFKC", ch.get("c"))) in (":", "X", "b", "k", "を")]


def check_js_colons(root, tool):
    # A relation loses its glue in a script. The explicit skips of
    # amsmath's mapping colon instead use the script symbol font's quad.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""同じ写像 $f:X\to Y$ と $g\colon X\to Y$ の字間を比べる。
\[
  f:X\to Y,\quad g\colon X\to Y
\]
添字 $A_{1:k}$ と $B_{a\colon b}$ を比べる。

条件 $\{x:x\in X\}$ と $\{y\colon y\in Y\}$ を比べる。
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + r"""同じ写像 $ f:X arrow.r Y $ と $ g colon X arrow.r Y $ の字間を比べる。

$$ f:X arrow.r Y, quad g colon X arrow.r Y $$

添字 $ A_(1:k) $ と $ B_(a colon b) $ を比べる。

条件 $ fixed(brace.l x:x in X brace.r) $ と $ fixed(brace.l y colon y in Y brace.r) $ を比べる。
"""
    _, _, exported = typeset(root, tool, yu, tex)
    if exported.count(r"\colon") != 4 or exported.count(" : ") != 4:
        raise ValueError(exported)

    ref, actual = colon_positions(root, "original"), colon_positions(root, "native")
    if sum(c == ":" for c, _ in ref) != 8 or len(ref) != len(actual) or any(
            c != d or abs(x-y) > .05 for (c, x), (d, y) in zip(ref, actual)):
        raise ValueError((ref, actual))


def check_js_mapping_stretch(root, tool):
    # Justification stretches only the outgoing skip of \colon. Six
    # occurrences accumulate a visible error if that skip is rigid.
    def sample(math):
        return ("写像" + "と".join([math] * 6)
                + "を与えたとき、各点における像を順に計算することができる。\n")
    # A large operator adds another thin space after the flexible skip.
    tex = (HEAD_LIST_TEX.split("上の結果")[0] + sample(r"$f\colon X$")
           + "\n" + r"写像 $f\colon \bigwedge^m X$ を考える。\end{document}")
    yu = (HEAD_LIST_YU.split("上の結果")[0] + sample("$ f colon X $")
          + "\n写像 $ f colon and.big^m X $ を考える。")
    compare_math_anchors(root, tool, yu, tex, list(":X" * 6 + "をを:Xを"), .05)


def check_operator_mapping_colon(root, tool):
    # Before \colon, amsmath's empty punctuation atom suppresses the
    # ordinary thin space after an operator, even with a subscript.
    tex = HEAD_LIST_TEX.split("上の結果")[0] + r"""写像 $\operatorname{pr}_X\colon X\times Y\to X$ を考える。
\[
  \operatorname{pr}\colon X\to Y,\quad \operatorname{pr} X
\]
\end{document}
"""
    yu = HEAD_LIST_YU.split("上の結果")[0] + r"""写像 $ op("pr")_X colon X times Y arrow.r X $ を考える。

$$ op("pr") colon X arrow.r Y, quad op("pr") X $$
"""
    typeset(root, tool, yu, tex)
    ref, actual = colon_positions(root, "original"), colon_positions(root, "native")
    if sum(c == ":" for c, _ in ref) != 2 or len(ref) != len(actual) or any(
            c != d or abs(x-y) > .05 for (c, x), (d, y) in zip(ref, actual)):
        raise ValueError((ref, actual))


def check_overlined_set(root, tool):
    # A rule over a set with a wide accent changes the required delimiter
    # size. The condition uses a relation, unlike an explicit \colon.
    before, after = "次で定義する。", "これでよい。"
    inner = r"A,\overline{\{\widehat x|_D:x\in E\}}^{\mathrm{op}}"
    source = 'A,overline(fixed(brace.l widehat(x)|_D:x in E brace.r))^("op")'
    tex = HEAD_LIST_TEX.split("上の結果")[0]
    yu = HEAD_LIST_YU.split("上の結果")[0]
    for raw, formula in [(r"\left(" + inner + r"\right)", f"({source})"),
                         ("(" + inner + ")", f"fixed(({source}))")]:
        tex += before + "\n\\[B=" + raw + "\\]\n" + after + "\n\n"
        yu += before + "\n\n$$ B=" + formula + " $$\n\n" + after + "\n\n"
    (root / "original.tex").write_text(tex + "\\end{document}\n", encoding="utf8")
    (root / "article.yu").write_text(yu, encoding="utf8")
    run(root, tool, "article.yu", "-o", "native.pdf")
    run(root, tool, "article.yu", "-o", "export.tex")
    exported = (root / "export.tex").read_text(encoding="utf8")
    if exported.count(r"\left(") != 1 or exported.count(r"\right)") != 1 or r"\colon" in exported:
        raise ValueError(exported)
    for name in ("original", "export"):
        run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", name + ".tex")
        run(root, "dvipdfmx", "-q", name + ".dvi")

    def markers(name):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name + ".pdf")
        return [(c, float(ch.get("x")), float(ch.get("y")))
                for ch in ET.fromstring(xml).iter("char")
                if (c := unicodedata.normalize("NFKC", ch.get("c"))) in ("次", "B", "こ")]
    ref = markers("original")
    if len(ref) != 6 or ref[4][1] - ref[1][1] < 2 or ref[2][2] - ref[0][2] < ref[5][2] - ref[3][2] + 1:
        raise ValueError(ref)
    for name in ("native", "export"):
        other = markers(name)
        if len(other) != len(ref) or any(a != b or abs(x-u) > .13 or abs(y-v) > .13
                                        for (a, x, y), (b, u, v) in zip(ref, other)):
            raise ValueError((name, ref, other))


def check_japanese_grid(root, tool):
    # Use the same imports as the ordinary Fuzukue manuscript. The
    # author sets indent in full-width characters and leading in bp.
    source = r"""use std::mark::format::*
use std::mark::article::*
use std::mark::jlreq::*
write_japanese(running="図と式", em=11, chars=35, leading=19, lines=34, indent=2,
               broken_penalty=250, line_penalty=20, widow_penalty=500,
               OPTIONS manuscript::get())
...
和文の途中にLatinと数字12を置く。

An increasing sequence of functions.
"""
    exports = []
    for modern, options in [(False, ""), (True, 'lmodern=true, page_breaks="tex",'),
                            (True, 'english=true, lmodern=true, balance=line_balance(hyphen=5000),')]:
        (root / "article.yu").write_text(source.replace("OPTIONS", options), encoding="utf8")
        for name in ("article.pdf", "returned.tex"):
            run(root, tool, "article.yu", "-o", name)
        exports.append((root / "returned.tex").read_text(encoding="utf8"))
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", "article.pdf")
        fonts = {ch.get("c"): f.get("name") for f in ET.fromstring(xml).iter("font")
                 for ch in f.iter("char")}
        latin = "LMRoman" if modern else "HaranoAji"
        if ("HaranoAji" not in fonts["和"] or any(latin not in fonts[c] for c in "LA")):
            raise ValueError((options, fonts))
    if len(set(exports)) != 1:
        raise ValueError("local grid choices changed the exported TeX")
    for marker in ("textwidth=385bp,textheight=638bp", r"\setlength{\parindent}{22bp}",
                   r"\linepenalty=20", r"\brokenpenalty=250", r"\widowpenalty=500"):
        if marker not in exports[0]:
            raise ValueError(("missing grid setting", marker))
    print("Japanese grid, independent Latin faces and TeX settings OK")


def check_ams_japanese(root, tool, engine, size):
    # amsart keeps its Latin optical sizes. min10 and upjisr-h use
    # different widths, side bearings, and line heights for the same text.
    body = ("深く，次に進む．終わり，つづく．小さいっを置く。"
            "条件「仮定」と・の間。カタカナ，東京へ行く。")
    text = "最初にABCを取る．" + body + "このとき$x$を固定する．" + body
    tex = r"""\RequirePackage{textcase}
\RequirePackage{plautopatch}
\documentclass[SIZEpt,dvipdfmx]{amsart}
\usepackage[haranoaji,noalphabet]{pxchfon}
\usepackage[hidelinks]{hyperref}
\usepackage{pxjahyper}
\begin{document}
\title{和文の比較}
\author{Example}
\maketitle
\section{準備}
TEXT

最後の行と数式$y=x$の間隔を調べる．
\end{document}
""".replace("SIZE", str(size)).replace("TEXT", text)
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::article::*
amsart(size=SIZE, japanese="ENGINE", manuscript::get())

...

\title: 和文の比較
\author: Example

# 準備

TEXT

最後の行と数式$ y=x $の間隔を調べる．
""".replace("SIZE", str(size)).replace("ENGINE", engine).replace("TEXT", text.replace("$x$", "$ x $"))
    (root / "original.tex").write_text(tex)
    (root / "article.yu").write_text(yu)
    for name in ("native.pdf", "export.tex"):
        run(root, tool, "article.yu", "-o", name)
    out = (root / "export.tex").read_text()
    for value in ("% !TeX program = " + engine, r"\RequirePackage{textcase}",
                  "]{amsart}", r"\usepackage{pxjahyper}", r"\section{準備}"):
        if value not in out:
            raise ValueError((engine, value, out[:480]))
    for name in ("original", "export"):
        for _ in range(2):
            run(root, engine, "-kanji=utf8", "-no-guess-input-enc", "-no-shell-escape",
                "-interaction=batchmode", "-halt-on-error", name + ".tex")
        run(root, "dvipdfmx", "-q", name + ".dvi")

    def letters(filename):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", filename)
        result = [(ch.get("c"), float(ch.get("x")), float(ch.get("y")))
                  for ch in ET.fromstring(xml).iter("char") if 0x3000 <= ord(ch.get("c")[0]) <= 0xffff]
        title = "".join(c for c, _, _ in result)
        if "和文の比較" not in title or "最後の行" not in title:
            raise ValueError((engine, filename, title))
        return result

    expected = letters("original.pdf")
    for name in ("native.pdf", "export.pdf"):
        actual = letters(name)
        if len(actual) != len(expected) or len(actual) < 80:
            raise ValueError((engine, name, len(expected), len(actual)))
        worst = max((max(abs(x-u), abs(y-v)), k, c, d, (x,y), (u,v))
                    for k, ((c,x,y), (d,u,v)) in enumerate(zip(expected, actual)))
        print(f"{engine} {name}: {len(actual)} Japanese characters, max difference {worst[0]:.3f} bp")
        if [x[0] for x in actual] != [x[0] for x in expected] or worst[0] > 0.2:
            raise ValueError((engine, name, worst))


def main():
    tool = shutil.which(os.environ.get("YULANG", "yulang"))
    if not tool:
        raise ValueError("set YULANG to the Yuami executable")
    first = []
    for em in (0, 2):
        with TemporaryDirectory() as folder:
            first.append(compare(Path(folder), str(Path(tool).resolve()), em))
    if not first[0].endswith("homeomorphism") or not first[1].endswith("homeomor-"):
        raise ValueError(f"expected a different break at 2em, saw {first}")
    with TemporaryDirectory() as folder:
        check_chapter_pitch(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_division_limit(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_japanese_grid(Path(folder), str(Path(tool).resolve()))
    for engine, size in (("platex", 10), ("uplatex", 11)):
        with TemporaryDirectory() as folder:
            check_ams_japanese(Path(folder), str(Path(tool).resolve()), engine, size)
    for setting, cost, count in [("", 10000, 8), ("hyphen_pages=true,", 0, 9),
                                 ("broken_penalty=9849,", 9849, 9),
                                 ("broken_penalty=9850,", 9850, 8)]:
        with TemporaryDirectory() as folder:
            check_pages(Path(folder), str(Path(tool).resolve()), setting, cost, count)
    for lead, club, widow, penalty, count in [(8, 10000, 150, 0, 8), (8, 0, 150, 9850, 9),
                                               (7, 150, 10000, 0, 8), (7, 0, 0, 0, 9)]:
        with TemporaryDirectory() as folder:
            check_pages(Path(folder), str(Path(tool).resolve()), f"broken_penalty={penalty},",
                        penalty, count, lead, club, widow)
    with TemporaryDirectory() as folder:
        check_local_height(Path(folder), str(Path(tool).resolve()))
    for upright in (False, True):
        with TemporaryDirectory() as folder:
            check_heading_list(Path(folder), str(Path(tool).resolve()), upright)
    with TemporaryDirectory() as folder:
        check_item_label_depth(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_proof_title_shape(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_theorem_head_spacing(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_heading_with_custom_item(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_heading_break(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_inline_math_widths(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_js_emergency_stretch(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_inline_math_edge(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_scripted_pairs(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_wide_before_bars(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_inline_atom_spacing(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_inline_limit_groups(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_inline_pair_skips(Path(folder), str(Path(tool).resolve()))
        check_inline_set_space(Path(folder), str(Path(tool).resolve()))
        check_inline_set_text(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_article_abstract_wrapping(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_article_proof_label(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_binary_operator_spacing(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_fixed_set_operators(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_inline_set_macros(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_inline_group_colons(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_inline_implications(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_lesson_glue(Path(folder), str(Path(tool).resolve()))
        check_display_boundaries(Path(folder), str(Path(tool).resolve()))
        check_caption_first(Path(folder), str(Path(tool).resolve()))
        check_statement_glue(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_theorem_math_text(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_fractional_measure(Path(folder), str(Path(tool).resolve()))
    for height, first in [(54, 7), (59, 8), (62, 8)]:
        with TemporaryDirectory() as folder:
            check_display_page(Path(folder), str(Path(tool).resolve()), height, first)
    with TemporaryDirectory() as folder:
        check_rule_page(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_labelled_break(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_depth_before_newpage(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_reserved_lines(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_ragged_heading(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_colored_opening(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_lua_typewriter(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_xetex_spaces(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_lua_description(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_section_sign(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_js_punctuation_bearings(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_js_text_arrows(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_js_dash_breaks(Path(folder), str(Path(tool).resolve()))
        check_js_slash_breaks(Path(folder), str(Path(tool).resolve()))
        check_js_hyphen_before_kanji(Path(folder), str(Path(tool).resolve()))
        check_js_font_and_color_breaks(Path(folder), str(Path(tool).resolve()))
        check_js_section_break(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_ja_dash(Path(folder), str(Path(tool).resolve()))
        check_japanese_emphasis(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_upright_text(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_emphasis_break(Path(folder), str(Path(tool).resolve()))
        check_statement_counter(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_appendix_heading(Path(folder), str(Path(tool).resolve()))
        check_norm_spacing(Path(folder), str(Path(tool).resolve()))
        check_word_space_and_parenthesis_scripts(Path(folder), str(Path(tool).resolve()))
        check_brace_spacing(Path(folder), str(Path(tool).resolve()))
        check_brace_ink(Path(folder), str(Path(tool).resolve()))
        check_inner_product_glue(Path(folder), str(Path(tool).resolve()))
        check_js_alignment_tags(Path(folder), str(Path(tool).resolve()))
        check_js_alignment_japanese_tags(Path(folder), str(Path(tool).resolve()))
        check_js_alignment_columns(Path(folder), str(Path(tool).resolve()))
        check_math_offsets_and_long_negation(Path(folder), str(Path(tool).resolve()))
        check_cases_skip_in_theorem(Path(folder), str(Path(tool).resolve()))
        check_japanese_math_period(Path(folder), str(Path(tool).resolve()))
        check_japanese_fraction_edges(Path(folder), str(Path(tool).resolve()))
        check_bold_scripts(Path(folder), str(Path(tool).resolve()))
        check_claim_line(Path(folder), str(Path(tool).resolve()))
        check_sans_number(Path(folder), str(Path(tool).resolve()))
        check_js_limit_text(Path(folder), str(Path(tool).resolve()))
        check_js_script_text(Path(folder), str(Path(tool).resolve()))
        check_parenthesized_distance(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_column_math(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_longtable_panels(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_manual_line_gap(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_compact_parskip(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_column_style(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_spread_table(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_fraction_pins(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_parskip_break(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_cm_math_outlines(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_ptex_article(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_ptex_contents(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_wrapped_contents(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_ptex_mixed(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_ptex_math(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_substack_pitch(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_minipage_caption(Path(folder), str(Path(tool).resolve()))
        check_centered_minipage(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_cramped_scripts(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_inference_rules(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_named_skip_before_theorem(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_named_skip_before_heading(Path(folder), str(Path(tool).resolve()))
        check_rule_before_heading(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_spanning_header(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_longtable_depth(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_js_formula_text(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_fixed_jot(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_single_tag(Path(folder), str(Path(tool).resolve()))
        check_list_tag(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_plain_tag_depth(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_column_spans(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_article_fonts(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_article_title_and_optics(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_js_text_fractions(Path(folder), str(Path(tool).resolve()))
        check_ja_fractions(Path(folder), str(Path(tool).resolve()))
        check_math_italic_pairs(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_js_math_arrows(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_js_limit_heights(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_js_scripted_accents(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_article_flush(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_js_centered_title(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_js_title_note_before_abstract(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_title_note_breaks(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_article_display_tag(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_article_proof(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_ptex_list_spacing(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_formula_gaps(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_contents_name(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_article_class_grid(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_article_floats(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_article_headings(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_article_wrapping(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_article_sizes(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_article_front(Path(folder), str(Path(tool).resolve()))
        check_article_title_shrink(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_statement_hyphens(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_remark_gap(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_bibliography_gap(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_display_edge(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_list_display_edge(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_display_script_glue(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_wide_tabular(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_heading_after_display(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_named_bibliography(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_bibliography_page_break(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_nocite(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_abbrv_blocks(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_mathoff(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_mathoff(Path(folder), str(Path(tool).resolve()), " ")
    with TemporaryDirectory() as folder:
        check_description_box(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_item_terms(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_inner_jot(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_split(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_flexible_tuple_bars(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_flexible_radical(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_fixed_radical_spacing(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_ragged_section(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_list_ending_in_prose(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_js_diagram_caption(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_mixed_list_hyphenation(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_proof_opening(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_named_proof_list(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_missing_reference_width(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_summary_math_size(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_float_table(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_display_after_float(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_list_before_proof_box(Path(folder), str(Path(tool).resolve()))
    # At 67 and 68 mm the next line only fits by counting the shrink
    # of textfloatsep. LaTeX attaches a top float after choosing the cut.
    for placement, height in (
        ("htbp", 70), ("htbp", 71), ("htbp", 72),
        ("t", 67), ("t", 68), ("t", 69), ("t", 70),
    ):
        with TemporaryDirectory() as folder:
            check_top_float(Path(folder), str(Path(tool).resolve()), placement, height)
    for page_break in ("newpage", "clearpage"):
        for height in (70, 72):
            with TemporaryDirectory() as folder:
                check_top_float(Path(folder), str(Path(tool).resolve()), "htbp", height, page_break)
    with TemporaryDirectory() as folder:
        check_mixed_number(Path(folder), str(Path(tool).resolve()))
    for height in (48.5, 51.75, 54):
        with TemporaryDirectory() as folder:
            check_align_page(Path(folder), str(Path(tool).resolve()), height)
    with TemporaryDirectory() as folder:
        check_vertical_display(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_typewriter_kern(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_opening_statement(Path(folder), str(Path(tool).resolve()))
    for date in ["", "12月", "December", "2026年12月27日"]:
        with TemporaryDirectory() as folder:
            check_one_author(Path(folder), str(Path(tool).resolve()), date)
    with TemporaryDirectory() as folder:
        check_one_author(Path(folder), str(Path(tool).resolve()), "2026年12月27日", cover=True)
    with TemporaryDirectory() as folder:
        check_js_bibliography_advances(Path(folder), str(Path(tool).resolve()))
        check_bibliography_margin(Path(folder), str(Path(tool).resolve()))
    for size, scale in [(11, 1.095), (12, 1.2)]:
        with TemporaryDirectory() as folder:
            check_sketch(Path(folder), str(Path(tool).resolve()), size, scale)
    with TemporaryDirectory() as folder:
        check_centered_sketch(Path(folder), str(Path(tool).resolve()))
    for inline in (False, True):
        with TemporaryDirectory() as folder:
            check_arrays(Path(folder), str(Path(tool).resolve()), inline)
    with TemporaryDirectory() as folder:
        check_js_colons(Path(folder), str(Path(tool).resolve()))
        check_js_mapping_stretch(Path(folder), str(Path(tool).resolve()))
        check_operator_mapping_colon(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_script_runs(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_step_caption_spacing(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_small_bold(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_js_limit_measure(Path(folder), str(Path(tool).resolve()))
        check_script_measure(Path(folder), str(Path(tool).resolve()))
    with TemporaryDirectory() as folder:
        check_overlined_set(Path(folder), str(Path(tool).resolve()))
    print("jsarticle mixed lines, page breaks, theorem lists, displays, arrays and fences OK")


if __name__ == "__main__":
    main()
