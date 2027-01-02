#!/usr/bin/env python3
"""Compare natural page breaks and baselines in amsart and native Yumark.

Requires pdflatex, mutool, and a yulang installation with Latin Modern fonts.
The --optical figure comparisons also require TikZ.
Set YULANG to test a particular executable and YUMARK_FONTS for its fonts.
"""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile
import textwrap
import xml.etree.ElementTree as ET


TEX = r"""\documentclass[10pt]{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\title{Notes on intervals}
\author{Temi Narita}
\begin{document}
\begin{abstract}
We describe a map between two intervals.
\end{abstract}
\maketitle
\section{Introduction}
"""

YUMARK = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::*
write_article manuscript::get()

...

\title: Notes on intervals
\author: Temi Narita
\abstract: We describe a map between two intervals.

# Introduction

"""

FRONT = ("Notes on intervals", "Temi Narita",
         "Abstract. We describe a map between two intervals.", "1. Introduction")
TOLERANCE = 1.0  # PDF bp from the top edge, as in check-yumark-ams-article.py


def run(root, *args):
    proc = subprocess.run(args, cwd=root, capture_output=True, timeout=60)
    if proc.returncode:
        raise RuntimeError(f"{args} failed\n{(proc.stdout + proc.stderr).decode(errors='replace')}")
    return proc.stdout


def normalized(text):
    return "".join(text.casefold().split())


def measure(root, filename, labels):
    xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", filename)
    pages = ET.fromstring(xml).findall("page")
    markers = {normalized(text): text for text in (*FRONT, *labels)}
    found = {}
    for number, page in enumerate(pages, 1):
        if (float(page.get("width")), float(page.get("height"))) != (612, 792):
            raise ValueError(f"{filename} page {number} is not US Letter")
        # Join text runs on the same baseline, including the small-caps heading.
        rows = []
        for ch in sorted(page.iter("char"), key=lambda c: float(c.get("y"))):
            y = float(ch.get("y"))
            if not rows or y - rows[-1][0] > 0.1:
                rows.append((y, []))
            rows[-1][1].append(ch)
        for y, chars in rows:
            chars.sort(key=lambda ch: float(ch.get("x")))
            key = normalized("".join(ch.get("c") for ch in chars))
            label = markers.get(key)
            if label is None or (number > 1 and label in FRONT):
                continue  # Ignore folios and repeated running heads.
            if label in found:
                raise ValueError(f"{filename} duplicates {label!r}")
            found[label] = (number, y)
    for label in markers.values():
        if label not in found:
            raise ValueError(f"{filename} lacks a single line for {label!r}")
    if list(found) != list(markers.values()):
        raise ValueError(f"{filename} changed reading order")
    return len(pages), found


def limits(index):
    # Short rows with repeated operators make accumulated script and jot
    # errors visible well before a page boundary.
    tex = r"""We can write each of the following limits.
\begin{align}
  a &= \liminf_{n\to m} x_n \notag \\
    &= \limsup_{n\to m} x_n, \label{aID}\\
  B &= \injlim_{i} A_i \notag \\
    &= \projlim_{i} C_i. \label{bID}
\end{align}
All the other terms agree.

"""
    yu = r"""We can write each of the following limits.

\align:
    $$
        a & =limits("lim inf")_(n -> m) x_n
    $$
    $$:aID
        & =limits("lim sup")_(n -> m) x_n,
    $$
    $$
        B & =limits("inj lim")_i A_i
    $$
    $$:bID
        & =limits("proj lim")_i C_i.
    $$

All the other terms agree.

"""
    return tex.replace("ID", str(index)), yu.replace("ID", str(index))


def manual_list(tex, yu, explicit):
    # TeX reserves the width of its sample, even when all labels are
    # shorter. Also exercise automatic measurement across 9 -> 10.
    width, count = ("99", 4) if explicit else ("12", 12)
    tex += "We close with several reference entries.\n\n"
    yu = "use std::mark::print::*\n" + yu + "We close with several reference entries.\n\n"
    tex += "\\begin{thebibliography}{" + width + "}\n"
    option = 'widest="' + width + '", ' if explicit else ''
    yu += "\\reference_list(" + option + "\"References\"):\n"
    for i in range(1, count+1):
        text = (f"A. Writer, A construction of finite covers for a family of compact intervals "
                f"and a simple application to open maps, Notes on Real Analysis {i} (2026), 27--32.")
        tex += f"\\bibitem{{a{i}}}" + text + "\n"
        yu += f'    \\bibitem("a{i}", "{i}")' + text + "\n\n"
    return tex + "\\end{thebibliography}\n", yu


def abstract_math(tex, yu, variant):
    raw = r"We study an affine section of the cone. The induced metric $d$ satisfies"
    body = "where the first term records the change in direction. This representation also controls convergence along rays and separates the two components."
    display = r"d(x,y)=D(x,y)+\frac{1}{2}|\log(1-x^2)-\log(1-y^2)|,"
    formula = 'd(x,y)=D(x,y)+frac(1,2)|op("log")(1-x^2)-op("log")(1-y^2)|,'
    if variant == "short":
        raw, display, formula = "We have", "x^2=y^2,", "x^2=y^2,"
    if variant == "end":
        body = ""
    if variant == "wide":
        tex = tex.replace(r"\begin{document}", r"""\setlength{\normalparindent}{19pt}
\setlength{\parindent}{\normalparindent}
\begin{document}""")
        yu = yu.replace("amsart(", "amsart(indent=19, ")
        raw += " the triangle inequality."
        display = formula = ""
    left, right = raw, raw.replace("$d$", "$ d $")
    if display:
        left += "\n\\[\n" + display + "\n\\]\n"
        right += "\n\n    $$ " + formula + " $$\n\n    "
    else:
        left += "\n\n"
        right += "\n\n    "
    left += body
    right += body
    tex = tex.replace("We describe a map between two intervals.",left)
    yu = yu.replace("abstract: We describe a map between two intervals.","abstract:\n    "+right)
    for _ in range(2):
        para = "The lines after the abstract use the full measure of the article. Their placement should be independent of the number of paragraphs in the summary.\n\n"
        tex +=para
        yu +=para
    return tex,yu


def line_costs(tex, yu, option):
    tex_option, yu_option = {
        "off": ("", ""),
        "hyphen": (r"\hyphenpenalty=10000", "hyphen_penalty=10000"),
        "literal": (r"\exhyphenpenalty=10000", "explicit_hyphen_penalty=10000"),
        "sloppy": (r"\sloppy", "tolerance=9999, emergency_stretch=3"),
        "initial": (r"\pretolerance=5000", "pretolerance=5000"),
        "negative": (r"\pretolerance=-1\tolerance=1500\hyphenpenalty=-40", "pretolerance=-1, tolerance=1500, hyphen_penalty=-40"),
        "adjacent": (r"\pretolerance=-1\tolerance=500\adjdemerits=0\doublehyphendemerits=100000\finalhyphendemerits=100000", "pretolerance=-1, tolerance=500, adjacent_demerits=0, double_hyphen_demerits=100000, final_hyphen_demerits=100000"),
    }[option]
    if tex_option:
        tex = tex.replace(r"\begin{document}", tex_option + "\n" + r"\begin{document}")
        yu = yu.replace("amsart(", "amsart(" + yu_option + ", ")
    for para in [
        "The continuous representation of this sequence of approximations gives a compactification of a family of distributions. ",
        "If finite-dimensional approximations converge, then the self-adjoint operators on the finite-dimensional subspace admit a unique continuous extension. ",
        "Many characterizations of convergence depend on the neighborhood of a compact set and on the concentration of the distribution near its boundary. ",
        "A measure-preserving self-map takes a well-defined kernel to a non-negative kernel and induces a one-to-one correspondence between the fixed points. ",
        "Consider a complete metric space with a finite measure and a sequence of continuous functions with disjoint supports. ",
        "The following consequence of the representation theorem will be useful for the classification of all these examples. ",
    ]:
        tex += para * 3 + "\n\n"
        yu += para * 3 + "\n\n"
    return tex, yu


def runin_sections(tex, yu):
    # A subheading with a continuation is the start of a justified
    # paragraph. A ragged setting changes both the spacing and the breaks.
    body = ("Consider a finite collection of open intervals in the real line. "
            "For every point in their union we can find a smaller interval "
            "whose closure is a compact subset of one of the original intervals. "
            "Choose one such interval and denote its left endpoint by a letter.")
    for title in ("An interval", "The open cover", "Disjoint families"):
        tex += "\\subsection{" + title + "}\n" + body + "\n\n"
        yu += "## " + title + "\n\n" + body + "\n\n"
    return tex, yu


def definition_signs(tex, yu, lmodern):
    tex = tex.replace(r"\begin{document}", (r"\usepackage[T1]{fontenc}\usepackage{lmodern}" if lmodern else "") +
                      r"\usepackage{mathtools}\newcommand{\norm}[1]{\lVert#1\rVert}\begin{document}")
    if lmodern:
        yu = yu.replace("amsart(", "amsart(lmodern=true, ")
    for i in range(1, 7):
        tex += (rf"Let $a_{i}\coloneqq b_{i}$ and $c_{i}\eqqcolon d_{i}$ be two given numbers. "
                rf"Write $X_{{a\coloneqq b}}$ for the interval they determine." + "\n\n")
        yu += (f"Let $ a_{i}:=b_{i} $ and $ c_{i}=:d_{i} $ be two given numbers. "
               "Write $ X_(a:=b) $ for the interval they determine.\n\n")
    # Keep the elastic binary spaces inside short pairs and user
    # functions. A scalable group is indivisible even at text size.
    yu = yu.replace("amsart(", "my norm arg = '$lr(|| \\arg; ||)$\namsart(")
    yu = yu.replace("amsart(", "my fixednorm arg = '$fixed(|| \\arg; ||)$\namsart(")
    for term, value in [(r"\left\|X_i-Y_i\right\|_2", "norm(X_i-Y_i)_2"),
                        (r"\norm{X_i-Y_i}_2", "fixed(|| X_i-Y_i ||)_2"),
                        (r"\norm{X_i-Y_i}_2", "fixednorm(X_i-Y_i)_2"),
                        (r"\norm{A_j\otimes_k B_j}", "fixednorm(A_j times.circle_k B_j)"),
                        (r"\lvert a=_i b\rvert", "fixed(| a =_i b |)"),
                        (r"\norm{a_{i+j}}", "fixednorm(a_(i+j))"),
                        (r"\lvert X_i-Y_i\rvert_2", "fixed(| X_i-Y_i |)_2"),
                        (r"\lvert X_i-Y_i\rvert_2", "abs(X_i-Y_i)_2")]:
        prefix = "Suppose the map from the real line to this normed space is continuous. Then "
        suffix = " is independent of the index and the triangle inequality gives an upper bound."
        tex += prefix + r"$d_i\coloneqq " + term + "$" + suffix + "\n\n"
        yu += prefix + "$ d_i:=" + value + " $" + suffix + "\n\n"
    return tex, yu


def extension_formulas(tex, yu, lmodern):
    # Omitting title matter isolates the size of the math boxes. At 12pt
    # these examples cross a page, so short display skips also stretch.
    tex = tex[:tex.index(r"\title")]
    yu = yu[:yu.index(r"\title:")]
    if lmodern:
        tex += "\\usepackage[T1]{fontenc}\n\\usepackage{lmodern}\n"
        yu = yu.replace("amsart(size=", "amsart(lmodern=true, size=")
    tex += "\\usepackage{amsmath,amssymb}\n\\begin{document}\n"
    formulas = [
        (r"\sum_{i=1}^n x_i", "sum_(i=1)^n x_i"),
        (r"\bigcup_{m\geq 1}A_m", "union.big_(m >= 1) A_m"),
        (r"\overline{\bigcup_{m\geq 1}\mathcal P(\Gamma^m)}^{\,\square}.",
         "overline(union.big_(m >= 1)cal(P)(Gamma^m))^(thin square.stroked)."),
        (r"\prod_{i=1}^n i", "product_(i=1)^n i"),
        (r"\bigcap_{m=1}^n X_m", "inter.big_(m=1)^n X_m"),
        (r"\int_0^1 f(t)\,dt", "integral_0^1 f(t) thin d t"),
        (r"\frac{1}{2}", "frac(1,2)"),
        (r"\overline{X}+\underline{Y}", "overline(X)+underline(Y)"),
        (r"\left(\frac{a}{b}\right)", "lr((frac(a,b)))"),
        (r"\sqrt{X^2+Y^2}", "sqrt(X^2+Y^2)"),
        (r"\sqrt{x}+\sqrt{y}", "sqrt(x)+sqrt(y)"),
        (r"\sqrt{a^2+b^2}", "sqrt(a^2+b^2)"),
        (r"\sqrt{\frac{a+b}{c}}", "sqrt(frac(a+b,c))"),
        (r"\frac{1+\frac{3}{4}}{2+\sqrt{x}}", "frac(1+frac(3,4),2+sqrt(x))"),
        (r"\overline{a_i}^2+\mathbb R+\mathfrak a+\Gamma", "overline(a_i)^2+bb(R)+frak(a)+Gamma"),
    ]
    for i, (original, native) in enumerate(formulas, 1):
        tex += f"Example {i}.\n\\[{original}\\]\n"
        yu += f"Example {i}.\n\n$$ {native} $$\n\n"
    return tex + "Last example.\n", yu + "Last example.\n"


def inline_formulas(tex):
    # A nonbreaking space stretches with the line. The last expression
    # needs a break after an operator at some of the five optical sizes.
    text = (
        "Section~2 describes the scales used below. Let $ x+y=z $ and $ a+b=c $ "
        "be the endpoints of our intervals. The map $ f:A@B $ and the map "
        "$ g:B@C $ have the same range. We obtain a limit by alternating "
        "these arrows at regular intervals.\n\n"
        "Whenever $ x+y=z $ we take the value $ z $ to be the new left side "
        "of a longer interval. For each $ k=1,2,3 $ the width is still bounded "
        "by $ t=1+a+b+c+d+e+f+g+h+i+j+k+l+m+n+o+p+q+r $.\n\n"
        # A centered dot can be a placeholder. The last two expressions
        # have a binary operator followed by punctuation or a relation.
        "Compare $ f(X;-DOT) $ and $ g(X;DOT) $ with $ x DOT y $.\n\n"
        "Let $ a+ $ denote the end. Compare $ (a+,b) $ and $ a+=b $ here.\n\n"
        # The two sets are ordinary braces. The list is long enough to
        # break inside |f-g| in text style. The fraction stays indivisible.
        "The distance between the two maps can be written as $ DISTANCE $ "
        "for every pair of functions on this space.\n\n"
        "The sets $ POWER $ and $ TALL $ have distinct boundaries.\n\n"
        "Take $ PAIRS $ and $ DUAL $ in the product.\n")
    for key, original, native in [
            ("DISTANCE", r"\inf\{\varepsilon\geq0\mid\pi(\{|f-g|>\varepsilon\})\leq\varepsilon\}",
             'limits("inf")fixed(brace.l epsilon >= 0 mid pi (fixed(brace.l |f-g|>epsilon brace.r)) <= epsilon brace.r)'),
            ("POWER", r"\{x\mid |x-a|\leq b^{q+1}\}", "fixed(brace.l x mid abs(x-a) <= b^(q+1) brace.r)"),
            ("PAIRS", r"A_i=\{(s,i)\mid s\geq r_i\}", "A_i=fixed(brace.l (s,i) mid s >= r_i brace.r)"),
            ("DUAL", r"B=\{(x,y)\mid x<y^2\}", "B=fixed(brace.l (x,y) mid x<y^2 brace.r)"),
            ("TALL", r"\left\{x\mid x>\frac{1}{2}\right\}", "lr(brace.l x mid x > frac(1,2) brace.r)")]:
        text = text.replace(key, original if tex else native)
    if tex:
        return text.replace(":", "\\colon ").replace("@", "\\to ").replace("DOT", "\\cdot ")
    return text.replace(":", " colon ").replace("@", " arrow.r ").replace("~", "\u00a0").replace("DOT", "dot")


def theorem_article(tex, yu, size, rich):
    # The same natural skip can have very different stretch and shrink.
    # Repeat the sequence across sheets to exercise the chosen page break.
    setup = "\\newtheorem{theorem}{Theorem}\n"
    if rich:
        setup += "\\linespread{1.25}\n"
        yu = yu.replace("manuscript::get()", f"leading={(size + 2) * 1.25}, manuscript::get()")
    tex = tex.replace("\\begin{document}", setup + "\\begin{document}")
    yu = "use std::mark::ams::theorem::*\n" + yu.replace(
        "amsart(size=", 'my theorem = newtheorem("Theorem", "theorem", "document")\namsart(size=')
    source = r"""A statement below.

\begin{theorem}
The conclusion holds.
\end{theorem}
\subsection{Intervals}
The bounds are sharp.

\begin{theorem}
The reverse inequality holds.
\end{theorem}
\begin{proof}
This follows by taking limits.
\end{proof}
Both terms are positive.

\begin{proof}
The second proof is short.
\end{proof}
\subsection{Limits}
Again the reasoning applies.

"""
    native = r"""A statement below.

\theorem: The conclusion holds.

## Intervals

The bounds are sharp.

\theorem: The reverse inequality holds.

\proof: This follows by taking limits.

Both terms are positive.

\proof: The second proof is short.

## Limits

Again the reasoning applies.

"""
    if not rich:
        return tex + source * 14, yu + native * 14
    source = source.replace("\\begin{theorem}\nThe conclusion", "\\begin{theorem}[Main case]\nThe conclusion")
    source = source.replace("\\begin{theorem}\nThe reverse", "\\begin{theorem}[Bound $ x+y $]\nThe reverse")
    source = source.replace("\\begin{proof}", "\\begin{proof}[Proof of the bound.]", 1)
    native = native.replace("\\theorem: The conclusion", '\\theorem(title="Main case"):\n    The conclusion')
    native = native.replace("\\theorem: The reverse", "\\theorem:\n    \\theorem_note[Bound $ x+y $]The reverse")
    native = native.replace("\\proof: This", "\\proof:\n    \\proof_heading[Proof of the bound.]This")
    return tex + source, yu + native


def list_article(tex, yu, custom):
    # Class defaults measure (13) once in the upright text face. An
    # explicit em is local to the list, including the theorem's italics.
    options = r"\newtheorem{result}{Result}" + "\n"
    if custom:
        options += r"""\usepackage{enumitem}
\setlist[enumerate]{leftmargin=2em,itemsep=0.25em,topsep=0.25em}
"""
    tex = tex.replace(r"\begin{document}", options + r"\begin{document}")
    yu = "use std::mark::ams::theorem::*\n" + yu.replace(
        "amsart(", 'my result = newtheorem("Result", "result", "document")\namsart(')
    body = (
        "The first value is positive and the second one is negative. These inequalities "
        "are stable under taking limits whenever all the maps are continuous.",
        "On every interval the value lies in the same range.",
        "There is a unique local minimum.",
        "The inequality holds for all $ x+y=z $ in the interval, and is strict at the two endpoints.",
    )
    for italic in (False, True):
        indent = "    " if italic else ""
        if italic:
            tex += "\\begin{result}\n"
            yu += "\\result:\n"
        intro = "Each function satisfies all the following conditions."
        tex += intro + "\n" + r"\begin{enumerate}"
        yu += indent + intro + "\n\n" + indent + r"\enumerate"
        if custom:
            tex += r"[label=\textup{(\roman*)}]"
            yu += '(spacing=0.25, label="(i)", margin=2, around=0.25)'
        tex += "\n"
        yu += ":\n"
        for i, item in enumerate(body, 1):
            tex += "\\item " + item + "\n"
            yu += f"{indent}    {i}. {item}\n\n"
        if not (custom or italic):
            # The last item ends both lists. Check label (a), the
            # accumulated margin and the space after the outer list.
            tex += "\\begin{enumerate}\n"
            yu += "    \\enumerate:\n"
            for i, item in enumerate(("Use the upper bound.", "Repeat for the lower bound."), 1):
                tex += "\\item " + item + "\n"
                yu += f"        {i}. {item}\n\n"
            tex += "\\end{enumerate}\n"
        tex += "\\end{enumerate}\n"
        if italic:
            tex += "\\end{result}\n"
        ending = "\nThis argument is independent of the choice of interval.\n\n"
        tex += ending
        yu += ending
    return tex, yu


def optical_spacing(tex, yu, mode, lmodern):
    # Long lines exercise expansion in both directions. A sentence
    # boundary and the pair Tw distinguish Latin Modern from CM.
    options = {"microtype": "", "protrusion": "[expansion=false]",
               "expansion": "[protrusion=false]"}
    package = r"\usepackage" + options[mode] + "{microtype}\n"
    if lmodern:
        package = "\\usepackage[T1]{fontenc}\n\\usepackage{lmodern}\n" + package
        yu = yu.replace("amsart(", "amsart(lmodern=true, ")
    tex = tex.replace(r"\title", package + r"\title")
    yu = yu.replace("amsart(", f"amsart({mode}=true, ")
    paragraphs = ["""A sequence of continuous maps may retain a remarkable property. Under
a sufficiently small change of the initial data, the associated family of
distributions can become difficult to distinguish. We approximate each
space by a finite collection of intervals and apply the construction
again. This procedure gives an explicit estimate for the relative error.""",
"""The following theorem gives a general framework for approximation
and convergence of probability measures. The calculation of the second
moment is elementary, but it requires some care at the boundary. In this
example the measure is supported on a compact subset of the real line.
For another application, consider a collection of smaller intervals on
which the functions take their largest values.""",
"""We first choose a partition and compare the images. All estimates are
uniform, including the one at the right endpoint of the interval. Two
consecutive terms differ by at most the length of the corresponding arc.
A suitable value of the constant is independent of the endpoints, and the
exceptional set can be chosen to have arbitrarily small measure.""",
        # OT1 digits, parentheses and operators expand in the surrounding
        # line. OML variables and the subscript in the same formula do not.
        """First compare $ f(123)+x=0 $ with $ g(269)+y=1 $ near the endpoints.
For every $ n $ the expression $ f_n(123)+g(456)=789 $ has the same value.
The sum $ 1+2+3+4+5+6=21 $ can be checked by pairing the outermost terms."""]
    body = "\n\n".join(" ".join(p.split()) for p in paragraphs) + "\n"
    return tex + body, yu + body


def coauthors(tex, yu):
    # The last 'and' stays with its name. A marked affiliation belongs
    # only to the title block. Short forms share a single running head.
    names = [
        ("A. M. Zimmerman", "Alexandra Marie Zimmerman"),
        ("F. Koizumi", "Francesca Koizumi"),
        ("N. Castillo", "Noah Castillo"),
        ("M. Washington", "Miriam Washington"),
    ]
    declarations = [rf"\author[{short}]{{{name}$^{{{i}}}$}}"
                    for i, (short, name) in enumerate(names, 1)]
    fields = [rf'\author(short="{short}"){{{name}$ ""^{i} $}}'
              for i, (short, name) in enumerate(names, 1)]
    tex = tex.replace(r"\author{Temi Narita}", "\n".join(declarations))
    yu = yu.replace(r"\author: Temi Narita", "\n\n".join(fields))
    tail = "\n\nA second page shows the running names.\n"
    tex += "This concludes the first observation.\n\n" + r"\newpage" + tail
    yu += "This concludes the first observation.\n\n" + r"\newpage()" + tail
    return tex, "use std::mark::print::*\n" + yu


def quotes(tex, yu):
    # Match a standalone quote, both forms of multiparagraph indentation,
    # and a local font size selected before the first line of the list.
    tex = tex.replace(r"\begin{document}", r"""\usepackage[T1]{fontenc}
\usepackage{lmodern}
\begin{document}""")
    yu = "use std::mark::print::*\n" + yu
    first = ("The first value is positive and the second one is negative. "
             "These inequalities are stable under taking limits whenever all of the maps are continuous.")
    tex += r"""Every term in this sequence is positive.

\begin{quote}
FIRST

Every function is bounded on this interval.
\end{quote}

Every interval has finite measure.

\begin{quotation}
The authors use these conditions throughout this proof.

We now turn to the case of a larger family.
\end{quotation}

This completes the argument.

\begin{quote}\small\ttfamily
projects/volume-one/notes/\\
circle\_study\_2026-01-09.tex
\end{quote}
Every interval has finite measure.
""".replace("FIRST", first)
    yu += r"""Every term in this sequence is positive.

\quote:
    FIRST

    Every function is bounded on this interval.

Every interval has finite measure.

\quotation:
    The authors use these conditions throughout this proof.

    We now turn to the case of a larger family.

This completes the argument.

\quote(size="small"):
    \code("projects/volume-one/notes/")\newline()\code("circle_study_2026-01-09.tex")

\noindent()

Every interval has finite measure.
""".replace("FIRST", first)
    return tex, yu


def literal_conditions(tex, yu):
    # Reuse the exact words in upright and italic prose. Only \text
    # should change face. The operator and both axes stay in math style.
    tex = tex.replace("\\begin{document}", "\\newtheorem{theorem}{Theorem}\n\\begin{document}")
    yu = "use std::mark::ams::theorem::*\nuse std::mark::ams::math::{*, align}\n" + yu.replace(
        "amsart(size=", 'my theorem = newtheorem("Theorem", "theorem", "document")\namsart(size=')
    original = r"""For example, we have
\begin{align*}
    x &= \inf_{\substack{i \subset R\\i\text{ is a finite interval}}} y_i,\\
    x &= \inf_{\substack{n>0\\a_n\text{ is bounded}}} b_n, \\
    y &= \text{the value of } x.
\end{align*}
This is always finite.
"""
    native = r"""For example, we have

\align:
    $$
        x & =limits("inf")_(substack(i subset R; i" is a finite interval"))y_i,
    $$
    $$
        x & =limits("inf")_(substack(n>0; a_n" is bounded")) b_n,
    $$
    $$
        y & = "the value of "x.
    $$

This is always finite.
"""
    tex += original + "\n\\begin{theorem}\n" + original + "\\end{theorem}\n"
    yu += native + "\n\\theorem:\n" + textwrap.indent(native, "    ")
    return tex, yu


def wide_alignments(tex, yu, size, right):
    # Leave just enough room to shift the entire alignment in the
    # first example. In the second, the first number needs its own
    # baseline. The middle row has no tag, and the last is taller.
    if right:
        tex = tex.replace(f"{size}pt]", f"{size}pt,reqno]")
        yu = yu.replace("amsart(", 'amsart(tags="right", ')
    yu = "use std::mark::ams::math::{*, align}\n" + yu
    wide = {8: 78, 9: 72, 10: 67, 11: 60, 12: 54}[size]
    for i, n in enumerate((wide - 3, wide)):
        digits = ("1234567890" * 8)[:n]
        tex += r"""Here is our result.
\begin{align}
  x & = DIGITS\label{firstID}\\
    & = y,\notag\\
  a & = \frac{1}{2}.\label{lastID}
\end{align}
All the terms agree.

""".replace("DIGITS", digits).replace("ID", str(i))
        yu += r"""Here is our result.

\align:
    $$:firstID
        x & = DIGITS
    $$
    $$
        & = y,
    $$
    $$:lastID
        a & = frac(1,2).
    $$

All the terms agree.

""".replace("DIGITS", digits).replace("ID", str(i))
    # Plain equations go through TeX's display rules. Shift a narrower
    # row without wrapping it, then put a wider one's number above or
    # below. Also try a sum whose binary spaces can shrink.
    for i, n in enumerate((wide - 3, wide, wide - 5)):
        digits = ("1234567890" * 8)[:n]
        if i == 2:
            digits = digits[:9] + " + " + digits[9:]
        tex += r"""In particular,
\begin{equation}
  x = DIGITS\label{plainID}
\end{equation}
All the terms agree.

""".replace("DIGITS", digits).replace("ID", str(i))
        yu += r"""In particular,

$$:plainID
    x = DIGITS
$$

All the terms agree.

""".replace("DIGITS", digits).replace("ID", str(i))
    return tex, yu


def check_ellipsis(root, yulang, size):
    # The marker after the formula measures the whole cluster, including
    # amsmath's trailing thin space before delimiters or an inline dollar.
    cases = [
        (r"a_1,\ldots,a_n", "a_1,dots.h,a_n"),
        (r"x+\cdots+y", "x+dots.h.c+y"),
        (r"x_{i,\ldots,j}", "x_(i,dots.h,j)"),
        (r"x_{i+\cdots+j}", "x_(i+dots.h.c+j)"),
        (r"a\ldots b", "a dots.h b"),
        (r"\ldots\quad\cdots", "dots.h quad dots.h.c"),
        (r"\ldots,\ldots", "dots.h,dots.h"),
        (r"x_{i_{a,\ldots,b}}", "x_(i_(a,dots.h,b))"),
        (r"x+\cdots,y", "x+dots.h.c,y"),
        (r"(x+\cdots)", "(x+dots.h.c)"),
        (r"x+\cdots", "x+dots.h.c"),
        (r"x_{i+\cdots}", "x_(i+dots.h.c)"),
        (r"(a,\ldots,b)", "(a,dots.h,b)"),
        # A later period and multiplication dot must still be searchable.
        (r"x.y\quad x\cdot y", "x.y quad x dot y"),
    ]
    # With \dots the last token alone does not determine the spacing.
    # A comma selects low dots without a trailing thin space.
    automatic = [
        (r"1,2,\dots", "1,2,dots", "…"),
        (r"1,\dots,n", "1,dots,n", "…"),
        (r"(a,\dots)", "(a,dots)", "…"),
        (r"a+\dots+b", "a+dots+b", "⋯"),
        (r"a\dots=b", "a dots=b", "⋯"),
        (r"a\dots\sum b", "a dots sum b", "⋯"),
        (r"a\dots\int b", "a dots integral b", "⋯"),
        (r"a\dots\int_0^1 b", "a dots integral_0^1 b", "⋯"),
        (r"a\dots\bot", "a dots bot", "…"),
        (r"a\dots\perp b", "a dots perp b", "⋯"),
        (r"a_{i,\dots}", "a_(i,dots)", "…"),
    ]
    cases.extend((source, yu) for source, yu, _ in automatic)
    cases.extend([(r"\#T", "hash T"), (r"X_{\#T}", "X_(hash T)")])
    tex = rf"\documentclass[{size}pt]{{amsart}}" + "\n\\begin{document}\n"
    yu = """use std::mark::format::*
use std::mark::typeset::*
use std::mark::print::*
use std::mark::ams::article::*
""" + f"amsart(size={size}, manuscript::get())\n...\n\n"
    for original, converted in cases:
        tex += f"Test ${original}$ Zebra.\n\n"
        yu += f"Test $ {converted} $ Zebra.\n\n"
    (root / "ref.tex").write_text(tex + "\\end{document}\n", encoding="utf8")
    (root / "article.yu").write_text(yu, encoding="utf8")
    for output in ("article.pdf", "returned.tex"):
        run(root, yulang, "article.yu", "-o", output)
    for source in ("ref.tex", "returned.tex"):
        run(root, "pdflatex", "-no-shell-escape", "-interaction=batchmode", "-halt-on-error", source)

    def markers(name):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name)
        chars = list(ET.fromstring(xml).iter("char"))
        if name == "article.pdf":
            actual = "".join(ch.get("c") for ch in chars)
            for cmd, symbol in [(r"\ldots", "…"), (r"\cdots", "⋯")]:
                expected = tex.count(cmd) + sum(glyph == symbol for _, _, glyph in automatic)
                if actual.count(symbol) != expected:
                    raise ValueError((size, name, "ellipsis text", symbol, actual))
            if actual.count("⋅") != 1 or actual.count(".") != len(cases) + 1:
                raise ValueError((size, name, "dot text", actual))
        positions = [(float(ch.get("x")), float(ch.get("y"))) for ch in chars if ch.get("c") == "Z"]
        if len(positions) != len(cases):
            raise ValueError((size, name, "missing ellipsis marker", positions))
        return positions

    expected = markers("ref.pdf")
    for name in ("article.pdf", "returned.pdf"):
        for (source, _), before, after in zip(cases, expected, markers(name)):
            if max(abs(x - y) for x, y in zip(before, after)) > .1:
                raise ValueError((size, name, source, before, after))


def check_tag_protrusion(root, yulang, size, mode, right, lmodern):
    # microtype's eqnum patch kerns both parentheses of the display
    # tag. It leaves \eqref and hand-written parentheses in \tag* alone.
    option = {"microtype": "", "protrusion": "[expansion=false]",
              "expansion": "[protrusion=false]"}[mode]
    tex = TEX[:TEX.index(r"\title")].replace("10pt", f"{size}pt" + (",reqno" if right else ""))
    if lmodern:
        tex += "\\usepackage[T1]{fontenc}\n\\usepackage{lmodern}\n"
    tex += "\\usepackage" + option + "{microtype}\n"
    tex += r"""\begin{document}
The estimate below has a custom tag.
\begin{equation*}
\left\|(I-H_{n,d})A\right\|_{(d)} \leq
\frac{2pq}{\sqrt{d(d-1)(n-2d+4)}}\lVert S\rVert_{(p)}\lVert T\rVert_{(q)}.
\tag{DH5}\label{bound}
\end{equation*}
Use \eqref{bound} twice. Keep the next tag as written.
\begin{equation*}x=y\tag*{(RAW)}\label{raw}\end{equation*}
The last equation has an automatic number.
\begin{equation}\label{last}z=x+y\end{equation}
See \eqref{last} again.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::print::*
use std::mark::ams::article::*
amsart(OPTIONSmanuscript::get())

...

The estimate below has a custom tag.

$$
    lr(|| (I-H_(n,d))A ||)_((d)) <=
    frac(2 p q,sqrt(d(d-1)(n-2 d+4)))fixed(|| S ||)_((p))fixed(|| T ||)_((q)).
    \tag("DH5") \label("bound")
$$

Use \paren_ref:bound; twice. Keep the next tag as written.

$$ x=y \tag_plain("(RAW)") \label("raw") $$

The last equation has an automatic number.

$$:last
    z=x+y
$$

See \paren_ref:last; again.
""".replace("OPTIONS", f"size={size}, {mode}=true, " + ('tags="right", ' if right else "")
            + ("lmodern=true, " if lmodern else ""))
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 134)
    assert r"\tag*{(RAW)}" in returned


def check_tags(root, yulang, size):
    # Two-digit subscripts must have one scriptspace in the display,
    # prose and inline math. Text after each reference measures its width.
    tex = r"""\documentclass[SIZEpt]{amsart}
\usepackage[hidelinks]{hyperref}
\begin{document}
See $\eqref{star}$ now, $\eqref{bi}$ here and \eqref{bi} again.
\begin{equation*}x=0\tag{$*$}\label{star}\end{equation*}
\begin{equation*}y=1\tag{BI$_{12}$}\label{bi}\end{equation*}
\begin{equation*}x=y\tag*{A-*}\label{text}\end{equation*}
See $\ref{text}$ again.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::print::*
use std::mark::ams::article::*
amsart(size=SIZE, manuscript::get())
...

See $ \eqnum("star") $ now, $ \eqnum("bi") $ here and \paren_ref:bi; again.

$$ x = 0 \label("star") \tag("∗") $$

$$ y = 1 \label("bi") \tag("BI₁₂") $$

$$ x = y \label("text") \tag_plain("A-*") $$

See $ \refnum("text") $ again.
"""
    (root / "ref.tex").write_text(tex.replace("SIZE", str(size)), encoding="utf8")
    (root / "article.yu").write_text(yu.replace("SIZE", str(size)), encoding="utf8")
    for output in ("article.pdf", "returned.tex"):
        run(root, yulang, "article.yu", "-o", output)
    for source in ("ref.tex", "returned.tex"):
        for _ in range(2):
            run(root, "pdflatex", "-no-shell-escape", "-interaction=batchmode", "-halt-on-error", source)
    trace = runpy.run_path(str(Path(__file__).with_name("tex-layout") / "ams_trace.py"))
    rows = trace["pdf_rows"]
    for name in ("article.pdf", "returned.pdf"):
        result = trace["compare"](rows(root / "ref.pdf"), rows(root / name), .5)
        if result["first"] or result["compared"] < 45:
            raise SystemExit(f"{size} pt equation tags in {name}: {result}")
        print(f"{size} pt tags in {name}, maximum difference {result['maximum']:.3f} bp")


def check_credits(root, yulang, size, *, revised=False):
    # \thanks is set at footnotesize, the body at small. Verify the
    # locally resolved lengths, the first page boundary and both colors.
    tex = r"""\documentclass[SIZEpt]{amsart}
\usepackage{xcolor}
\title{Notes on intervals}
\author{Temi Narita}
\thanks{\textcolor{red}{North hall\\Old contact}\\[1em]\textcolor{blue}{South hall\\New contact}.}
\begin{document}
\maketitle
\section{Introduction}
{\small Main statement.\\[0.4ex]Next statement.}
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*
my red = textcolor(255, 0, 0)
my blue = textcolor(0, 0, 255)
amsart(size=SIZE, manuscript::get())
...

\title: Notes on intervals

\author: Temi Narita

\thanks:
    \red[North hall\newline()Old contact]\linebreak(unit="em", 1.0)\blue[South hall\newline()New contact].

# Introduction

\small[Main statement.\linebreak(unit="ex", 0.4)Next statement.]
"""
    if revised:
        # latexdiff stores the small title and new address in the preamble.
        # Check the advances inside both spans, including the last letter.
        tex = tex.replace(r"\title{Notes", r"\title{\textcolor[RGB]{255,0,0}{{\scriptsize Prior}} {\sf Next} Notes")
        yu = yu.replace(r"\title: Notes", r"\title: \red[\scriptsize[Prior]] \textnormal[\sans_serif[Next]] Notes")
        tex = tex.replace(r"South hall\\New contact", r"\textsf{South hall}\\\textsf{New contact}")
        yu = yu.replace(r"\blue[South hall\newline()New contact]",
                        r"\blue[\sans_serif[South hall]]\newline()\blue[\sans_serif[New contact]]")
    (root / "ref.tex").write_text(tex.replace("SIZE", str(size)), encoding="utf8")
    (root / "article.yu").write_text(yu.replace("SIZE", str(size)), encoding="utf8")
    for output in ("article.pdf", "returned.tex"):
        run(root, yulang, "article.yu", "-o", output)
    for source in ("ref.tex", "returned.tex"):
        run(root, "pdflatex", "-no-shell-escape", "-interaction=batchmode", "-halt-on-error", source)

    def positions(name):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name)
        pages = ET.fromstring(xml).findall("page")
        if len(pages) != 1:
            raise ValueError((name, len(pages)))
        chars = list(pages[0].iter("char"))
        text = "".join(ch.get("c") for ch in chars)
        result = []
        for word in ("Main", "Next", "North", "Old", "South", "New"):
            ch = chars[text.index(word)]
            result.append((ch.get("color"), float(ch.get("x")), float(ch.get("y"))))
        if revised:
            for word in ("PRIOR", "NEXT", "South", "New"):
                start = text.index(word)
                for ch in chars[start:start + len(word)]:
                    result.append((ch.get("color"), float(ch.get("x")), float(ch.get("y"))))
        return result

    ref = positions("ref.pdf")
    for name in ("article.pdf", "returned.pdf"):
        got = positions(name)
        if any(a != b or max(abs(x-u), abs(y-v)) > .08
               for (a, x, y), (b, u, v) in zip(ref, got)):
            raise ValueError((size, name, ref, got))
    print(f"{size} pt colored credits and local line spacing (revised={revised}) OK")


def segments(root, name, page=1):
    data = run(root, "mutool", "draw", "-q", "-F", "trace", "-o", "-", name, str(page))
    edges = []
    for path in ET.fromstring(data).iter("stroke_path"):
        a, b, c, d, e, f = map(float, path.get("transform").split())
        points = [(float(p.get("x")), float(p.get("y"))) for p in path
                  if p.tag in ("moveto", "lineto")]
        if len(points) != 2:
            raise ValueError((name, "expected one edge per path", points))
        # The PDFs use opposite y directions. Compare physical endpoints.
        pair = sorted((a*x + c*y + e, b*x + d*y + f) for x, y in points)
        edges.append((*pair[0], *pair[1], abs(d) * float(path.get("linewidth"))))
    return edges


def roundtrip_positions(root, yulang, tex, yu, minimum, *, project=lambda pages: pages):
    (root / "ref.tex").write_text(tex)
    (root / "article.yu").write_text(yu)
    for name in ("article.pdf", "returned.tex"):
        run(root, yulang, "article.yu", "-o", name)
    for name in ("ref.tex", "returned.tex"):
        for _ in range(2):
            run(root, "pdflatex", "-no-shell-escape", "-interaction=batchmode", "-halt-on-error", name)
    trace = runpy.run_path(str(Path(__file__).with_name("tex-layout") / "ams_trace.py"))
    rows = trace["pdf_rows"]
    ref = project(rows(root / "ref.pdf"))
    for name in ("article.pdf", "returned.pdf"):
        summary = trace["compare"](ref, project(rows(root / name)), .2)
        if summary["first"] or summary["compared"] < minimum:
            raise ValueError((name, summary))
    return (root / "returned.tex").read_text(), ref, trace


def accent_article(size, lmodern):
    # A tall accent next to a deep script can replace baselineskip
    # with lineskip. The following baseline tests the actual height.
    tex = TEX[:TEX.index(r"\title")].replace("10pt", f"{size}pt")
    if lmodern:
        tex += "\\usepackage[T1]{fontenc}\\usepackage{lmodern}\n"
    tex += "\\begin{document}\n"
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::{*, dot}
amsart(size=SIZE, manuscript::get())

...

""".replace("SIZE", str(size))
    if lmodern:
        yu = yu.replace("amsart(", "amsart(lmodern=true, ")
    accents = [
        ("tilde", "tilde"), ("hat", "hat"), ("bar", "bar"), ("vec", "arrow"),
        ("check", "check"), ("acute", "acute"), ("grave", "grave"), ("breve", "breve"),
        ("mathring", "ring"), ("dot", "dot"), ("ddot", "ddot"),
        ("widehat", "widehat"), ("widetilde", "widetilde"),
    ]
    for command, name in accents:
        tex += (rf"Fix a mapping $f_{{\{command}{{X}}}}$ of the two sets." + "\n\n"
                rf"Let $\{command}{{X}}$ and $\{command}{{x}}$ be given." + "\n\n")
        tex += (rf"Write $\{command}{{X}}_i$ and $\{command}{{x}}^2$ for the next pair." + "\n\n")
        yu += (f"Fix a mapping $ f_({name}(X)) $ of the two sets.\n\n"
               f"Let $ {name}(X) $ and $ {name}(x) $ be given.\n\n")
        yu += f"Write $ {name}(X)_i $ and $ {name}(x)^2 $ for the next pair.\n\n"
    tex += (r"Fix $\widehat{\mu}_{\beta_1}$ and $\widetilde{\rho}_B$ together." + "\n\n"
            r"Write $W\hookrightarrow X\hookleftarrow Z$ between sets." + "\n\n"
            r"Write $x\mapsto f(x)$ and $W\longmapsto X$ for the rules." + "\n\n"
            r"Let $v_{x\mapsto X}$ and $v_{y\hookrightarrow Y}$ be given." + "\n\n")
    yu += ("Fix $ widehat(mu)_(beta_1) $ and $ widetilde(rho)_B $ together.\n\n"
           "Write $ W arrow.r.hook X arrow.l.hook Z $ between sets.\n\n"
           "Write $ x mapsto f(x) $ and $ W arrow.r.bar.long X $ for the rules.\n\n"
           "Let $ v_(x mapsto X) $ and $ v_(y arrow.r.hook Y) $ be given.\n\n")
    return tex + "\\end{document}\n", yu


def text_lines(pages):
    # A combining accent and the OT1 spacing accent need not have
    # the same Unicode value. Compare the glyphs of the body text
    # and the trailing sentence, including their baseline.
    import unicodedata
    result = []
    for page in pages:
        lines = []
        for line in page["lines"]:
            key = line["key"]
            if not key.startswith(("fix", "let", "write")):
                continue
            pairs = [(c, x) for k, x in zip(key, line["positions"])
                     for c in unicodedata.normalize("NFD", k) if "a" <= c <= "z"]
            lines.append(dict(line, key="".join(c for c, _ in pairs),
                              positions=[x for _, x in pairs]))
        result.append(dict(page, lines=lines))
    return result


def check_accent_styles(root, yulang, size, lmodern):
    tex, yu = accent_article(size, lmodern)
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 750, project=text_lines)
    for command in ("vec", "hat", "tilde", "mathring", "check", "dot", "breve", "bar",
                    "acute", "grave", "ddot", "widehat", "widetilde",
                    "hookrightarrow", "hookleftarrow", "longmapsto"):
        if "\\" + command not in returned:
            raise ValueError(f"Missing \\{command} in returned article")


def check_variant_limits(root, yulang):
    # Check the height and depth of the entire operator in text, displays and scripts.
    tex = r"""\documentclass[10pt]{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
Four decorated limits: $\varprojlim_i A_i$, $\varinjlim_i B_i$, $\varlimsup_n x_n$ and $\varliminf_n y_n$.
\[
\varprojlim_i A_i \quad \varinjlim_i B_i \quad \varlimsup_n x_n \quad \varliminf_n y_n
\]
Compare the two families of maps.
\[
\varprojlim_{n\to\infty} X_n = \varinjlim_m Y_m
\]
The same marks also appear in scripts.
\[
a_{\varprojlim_i X_i}\quad b_{\varinjlim_i Y_i}\quad c_{\varlimsup_i P_i}\quad d_{\varliminf_i Q_i}
\]
This ends the comparison.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::*
amsart(size=10, manuscript::get())

...

Four decorated limits: $ varprojlim_i A_i $, $ varinjlim_i B_i $, $ varlimsup_n x_n $ and $ varliminf_n y_n $.

$$ varprojlim_i A_i quad varinjlim_i B_i quad varlimsup_n x_n quad varliminf_n y_n $$

Compare the two families of maps.

$$ varprojlim_(n -> infinity) X_n = varinjlim_m Y_m $$

The same marks also appear in scripts.

$$ a_(varprojlim_i X_i) quad b_(varinjlim_i Y_i) quad c_(varlimsup_i P_i) quad d_(varliminf_i Q_i) $$

This ends the comparison.
"""
    for size in (10, 11, 12):
        returned, _, _ = roundtrip_positions(
            root, yulang, tex.replace("10pt", f"{size}pt"),
            yu.replace("size=10", f"size={size}"), 180)
        for name in ("varprojlim", "varinjlim", "varlimsup", "varliminf"):
            if "\\" + name not in returned:
                raise ValueError((size, name, returned))


def check_long_arrow_limits(root, yulang):
    # \relbar uses a smashed minus. Its taller plus-sign metrics must not
    # lift an overscript or add lineskip after the preceding text line.
    yu = YUMARK[:YUMARK.index(r"\title")].replace(
        "std::mark::ams::*", "std::mark::ams::article::*\nuse std::mark::ams::math::*").replace(
        "write_article manuscript::get()", "amsart(manuscript::get())")
    tex = TEX[:TEX.index(r"\title")] + "\\begin{document}\n"
    text = ("A preliminary observation on the sequence of probability measures. "
            "For every test function we have $ X R Y $ and $ Y L X $. "
            "The conclusion holds at each point of continuity.")
    tex += text.replace(" R ", r" \overset{\mathrm P}{\longrightarrow} ").replace(
        " L ", r" \overset{\mathrm d}{\longleftarrow} ") + "\n\\end{document}\n"
    yu += text.replace(" R ", ' overset("P",arrow.r.long) ').replace(
        " L ", ' overset("d",arrow.l.long) ')
    source, _, _ = roundtrip_positions(root, yulang, tex, yu, 125)
    if r"\longrightarrow" not in source or r"\longleftarrow" not in source:
        raise ValueError("Lost the annotated long arrows in returned TeX")


def check_typewriter_words(root, yulang):
    # Keep a texttt identifier whole even when \nolinkurl could put the
    # prefix on the preceding line. Both forms may occur in one paragraph.
    yu = YUMARK[:YUMARK.index(r"\title")].replace(
        "std::mark::ams::*", "std::mark::ams::article::*\nuse std::mark::print::*").replace(
        "write_article manuscript::get()", "amsart(size=11, manuscript::get())")
    tex = TEX[:TEX.index(r"\title")].replace("10pt", "11pt")
    text = ("The arguments in the preceding sections use a second assertion in "
            "TOOL and then establish the particular case of CLAIM. "
            "Keep the previous assertion in mind for the following example.")
    name = "sec:auxiliary-claim"
    yu += text.replace("TOOL", rf'\typewriter("{name}")').replace("CLAIM", rf'\code("{name}")')
    tex += "\\usepackage{hyperref}\n\\begin{document}\n"
    tex += text.replace("TOOL", rf"\texttt{{{name}}}").replace("CLAIM", rf"\nolinkurl{{{name}}}")
    tex += "\n\\end{document}\n"
    for extended in (False, True):
        reference = tex.replace("{hyperref}", "{hyperref,xurl}") if extended else tex
        article = yu.replace("amsart(", "amsart(xurl=true, ") if extended else yu
        source, _, _ = roundtrip_positions(root, yulang, reference, article, 150)
        if (r"\usepackage{xurl}" in source) != extended:
            raise ValueError("Unexpected URL break policy in returned article")
        for command in ("texttt", "nolinkurl"):
            if rf"\{command}{{{name}}}" not in source:
                raise ValueError("Missing typewriter form " + command)


def check_text_accents(root, yulang):
    # The accents should not change the design sizes of the surrounding
    # lines. Exercise uppercasing in the running title as well as prose.
    base = YUMARK[:YUMARK.index(r"\title")].replace(
        "std::mark::ams::*", "std::mark::ams::article::*").replace(
        "write_article manuscript::get()", "amsart(size=11, manuscript::get())")
    text = ("Café, Noël, René, código and Zürich.\n\n"
            "The previous paragraph does not change the width of this one. "
            "In particular the same bound $ P(X) = 1 $ holds for all intervals.")
    for modern in (False, True):
        yu = base + text
        fonts = ""
        if modern:
            fonts = "\\usepackage[T1]{fontenc}\n\\usepackage{lmodern}\n"
            yu = yu.replace("amsart(", "amsart(lmodern=true, ")
        tex = TEX[:TEX.index(r"\title")].replace("10pt", "11pt") + fonts
        tex += "\\begin{document}\n" + text + "\n\\end{document}\n"
        source, _, _ = roundtrip_positions(root, yulang, tex, yu, 110)
        if ("{lmodern}" in source) != modern or ("{fontenc}" in source) != modern:
            raise ValueError("An accent changed the text family")

    yu = base + r"""\title: «þing» and ŋ

\author: Sąsiedztwo

Łódź and São Paulo. First test «»ÞþĄąĘęĮįŊŋŲųǪǫ˛‚„‹›. Then use the ordinary text again.
"""
    (root / "fallback.yu").write_text(yu)
    run(root, yulang, "fallback.yu", "-o", "fallback.tex")
    source = (root / "fallback.tex").read_text()
    if (r"\usepackage[T1,OT1]{fontenc}" not in source or "{lmodern}" in source
            or r"\RequirePackage{textcase}" not in source):
        raise ValueError("Expected local encoding fallbacks")
    for _ in range(2):
        run(root, "pdflatex", "-no-shell-escape", "-interaction=batchmode",
            "-halt-on-error", "fallback.tex")
    log = (root / "fallback.log").read_text(errors="replace")
    if "Missing character:" in log:
        raise ValueError("Missing accented letter")


def check_script_radicals(root, yulang):
    # At 10pt the two signs are from cmsy7 and cmsy5. Reusing cmsy10
    # shortens both roots, thins their rules and moves the final Z.
    tex = TEX[:TEX.index(r"\title")] + r"""\begin{document}
Let $x^{\sqrt{a}}X\quad x^{y^{\sqrt{b}}}Y\quad \sqrt{x}+1=Z.$
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(manuscript::get())

...

Let $ x^(sqrt(a)) X quad x^(y^(sqrt(b))) Y quad sqrt(x)+1=Z. $
"""
    roundtrip_positions(root, yulang, tex, yu, 12)
    ref = sorted(segments(root, "ref.pdf"))
    if len(ref) != 3:
        raise ValueError(ref)
    for name in ("article.pdf", "returned.pdf"):
        actual = sorted(segments(root, name))
        if len(actual) != len(ref) or any(
                abs(a[4]-b[4]) > .005 or max(abs(x-y) for x, y in zip(a[:4], b[:4])) > .06
                for a, b in zip(ref, actual)):
            raise ValueError((name, ref, actual))


def check_repeated_displays(root, yulang):
    for size in (8, 10, 12):
        check_display_series(root, yulang, size)


def check_display_series(root, yulang, size):
    # Measure first-to-last advance within each series. This catches
    # sub-point drift even if the first baseline has a different offset.
    samples = [
        (r"\frac{a}{b}", "frac(a,b)"),
        (r"\sqrt{\frac{a}{b}}", "sqrt(frac(a,b))"),
        (r"\sqrt{\sqrt{1+\frac{a}{b}}}+\sqrt{\frac{1+\frac{x}{y}}{a+b}}",
         "sqrt(sqrt(1+frac(a,b)))+sqrt(frac(1+frac(x,y),a+b))"),
    ]
    if size != 10:
        # The fourth radical determines the top and the third determines
        # the bottom at 12 pt. The sum uses both optical script metrics.
        samples = [
            (r"\sqrt{x}+\sqrt{x^2+y^2}+\sqrt{\frac{a}{b}}+\sqrt{1+\frac{a^2}{b^2}}",
             "sqrt(x)+sqrt(x^2+y^2)+sqrt(frac(a,b))+sqrt(1+frac(a^2,b^2))"),
            (r"\sum_{j=1}^n\frac{1}{j}", "sum_(j=1)^n frac(1,j)"),
            (r"\frac{a^2}{1+t^2}", "frac(a^2,1+t^2)"),
        ]
    count = 5 if size == 12 else 6
    tex = TEX[:TEX.index(r"\title")].replace("10pt", f"{size}pt")
    tex += "\\begin{document}\nRepeated displays.\n"
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(size=SIZE, manuscript::get())

...

Repeated displays.

""".replace("SIZE", str(size))
    for formula, source in samples:
        tex += ("\\[" + formula + "=Z.\\]\n") * count
        yu += ("$$ " + source + "=Z. $$\n\n") * count
    roundtrip_positions(root, yulang, tex + "\\end{document}\n", yu, count * len(samples))

    def advances(name):
        xml = ET.fromstring(run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name))
        ys = [float(c.get("y")) for c in xml.iter("char") if c.get("c") in ("Z", "𝑍")]
        if len(ys) != count * len(samples):
            raise ValueError((name, ys))
        return [ys[i+count-1] - ys[i] for i in range(0, len(ys), count)]

    ref = advances("ref.pdf")
    for name in ("article.pdf", "returned.pdf"):
        actual = advances(name)
        if max(abs(a-b) for a, b in zip(ref, actual)) > .012:
            raise ValueError((size, name, ref, actual))


def check_short_radicals(root, yulang):
    # Compare relative to the radicand, so rounding in the page builder
    # cannot conceal a shifted vinculum. Both signs use the one-em CMSY.
    tex = TEX[:TEX.index(r"\title")] + r"""\begin{document}
Short radicals.
\[\sqrt{x}+\sqrt{y}=Z.\]
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(manuscript::get())

...

Short radicals.

$$ sqrt(x)+sqrt(y)=Z. $$
"""
    roundtrip_positions(root, yulang, tex, yu, 12)

    def offsets(name):
        xml = ET.fromstring(run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name))
        baseline, = [float(c.get("y")) for c in xml.iter("char") if c.get("c") in ("Z", "𝑍")]
        return [baseline - y for _, y, *_ in sorted(segments(root, name))]

    ref = offsets("ref.pdf")
    for name in ("article.pdf", "returned.pdf"):
        actual = offsets(name)
        if len(ref) != 2 or len(actual) != 2 or max(abs(a-b) for a, b in zip(ref, actual)) > .004:
            raise ValueError((name, ref, actual))


def check_assembled_radicals(root, yulang):
    # Crossing from CMEX's four fixed sizes to an assembly changes
    # both the check's width and the height available to its radicand.
    tex = TEX[:TEX.index(r"\title")] + r"""\begin{document}
One long radical and one nested expression.
\[
\sqrt{\begin{matrix}a\\b\\c\\d\end{matrix}}+
\sqrt{1+\left(\begin{matrix}a\\b\\c\\d\end{matrix}\right)^2}=B.
\]
Now compare $\frac{x}{y}$ and $a^{\frac{1}{2}}$.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(manuscript::get())

...

One long radical and one nested expression.

$$ sqrt(matrix(a;b;c;d))+sqrt(1+lr((matrix(a;b;c;d)))^2)=B. $$

Now compare $ frac(x,y) $ and $ a^(frac(1,2)) $.
"""
    roundtrip_positions(root, yulang, tex, yu, 36)
    ref = sorted(segments(root, "ref.pdf"))
    if len(ref) != 4:
        raise ValueError(ref)
    for name in ("article.pdf", "returned.pdf"):
        actual = sorted(segments(root, name))
        if len(actual) != len(ref) or any(
                abs(a[4]-b[4]) > .005 or max(abs(x-y) for x, y in zip(a[:4], b[:4])) > .08
                for a, b in zip(ref, actual)):
            raise ValueError((name, ref, actual))
    text = run(root, "mutool", "draw", "-q", "-F", "txt", "-o", "-", "article.pdf").decode()
    if text.count("√") != 2 or any(0xf1000 <= ord(c) < 0xf1200 for c in text):
        raise ValueError(("radical text extraction", text))


def check_scripted_fences(root, yulang):
    # The closing parenthesis owns the outer exponent. A paragraph may
    # still break at the direct sum, but never at the minus in a power.
    tex = r"""\documentclass[11pt,a4paper]{amsart}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage[margin=28mm]{geometry}
\usepackage{amssymb,mathtools}
\begin{document}
Suppose that $n>1$. For the following relation let us take a nonzero element of
$(\mathbb R^{K_n} \oplus \mathbb R_{\text{triv}}^{n-K_n})^{\otimes d}$.
The next term has a square bracket $[A^i+B^j]^2$, as well as an ordinary sum $(a+b)^k$.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::*
amsart(size=11, paper="a4", margin=28, lmodern=true, mathtools=true, manuscript::get())

...

Suppose that $ n>1 $. For the following relation let us take a nonzero element of $ fixed((bb(R)^(K_n) plus.circle bb(R)^(n-K_n)_("triv")))^(times.circle d) $. The next term has a square bracket $ fixed([A^i+B^j])^2 $, as well as an ordinary sum $ (a+b)^k $.
"""
    source, _, _ = roundtrip_positions(root, yulang, tex, yu, 130)
    if r"\oplus" not in source or r")^{\otimes d}" not in source:
        raise ValueError("A script changed its attachment")


def check_accented_operators(root, yulang):
    # A large operator under a math accent is already boxed.
    # Its subscript must clear that box, not a single text letter.
    tex = TEX[:TEX.index(r"\title")] + r"""\begin{document}
We form the completed sum of finite-dimensional factors.
\[
 V=\widehat{\bigoplus}_{j\geq 0} V_j,\qquad H=\widehat{\bigotimes}_{s\in S} H_s.
\]
The next baseline also records the depth of the index.
\end{document}
"""
    yu = YUMARK[:YUMARK.index(r"\title")] + r"""We form the completed sum of finite-dimensional factors.

$$ V=widehat(plus.o.big)_(j >= 0)V_j, wide H=widehat(times.o.big)_(s in S)H_s. $$

The next baseline also records the depth of the index.
"""
    roundtrip_positions(root, yulang, tex, yu, 91)


def check_overlaid_relations(root, yulang):
    # Both clauses start immediately below a fraction. Its depth
    # forces lineskip, so the next line reveals the relation height.
    for size, lm in ((10, False), (11, True), (12, False)):
        tex = TEX[:TEX.index(r"\title")].replace("10pt", f"{size}pt")
        if lm:
            tex += "\\usepackage[T1]{fontenc}\\usepackage{lmodern}\n"
        tex += "\\begin{document}\n"
        yu = YUMARK[:YUMARK.index(r"\title")].replace(
            "std::mark::ams::*", "std::mark::ams::article::*").replace(
            "write_article manuscript::get()", f"amsart(size={size}, {'lmodern=true, ' if lm else ''}manuscript::get())")
        for source, token in ((r"\ne", "!="), (r"\notin", "in.not")):
            tex += ("Consider the following assertion about elements of the domain.\n"
                    r"\[ \frac{1}{x+y}\]" + "\n"
                    rf"whenever $x {source} y$. Hence the bound holds for all points." + "\n\n")
            yu += ("Consider the following assertion about elements of the domain.\n\n"
                   "$$ frac(1,x+y) $$\n\n"
                   f"whenever $ x {token} y $. Hence the bound holds for all points.\n\n")
        roundtrip_positions(root, yulang, tex + "\\end{document}\n", yu, 157)


def check_final_color_space(root, yulang):
    # A color pop after the final space gives TeX two real candidates
    # for ending the paragraph. This sentence takes the earlier break.
    tex = TEX[:TEX.index(r"\title")] + "\\usepackage{xcolor}\n\\begin{document}\n"
    yu = YUMARK[:YUMARK.index(r"\title")].replace(
        "std::mark::ams::*", "std::mark::ams::article::*\nuse std::mark::print::*").replace(
        "write_article manuscript::get()", "amsart(manuscript::get())")
    text = "The hypotheses of our main theorem are satisfied in each of the examples above."
    for tail in (" ", ""):
        tex += "\\textcolor{blue}{" + text + tail + "}\n\nThe final paragraph.\n\n"
        yu += "\\textcolor(0,0,255)[" + text + tail + "]\n\nThe final paragraph.\n\n"
    _, ref, _ = roundtrip_positions(root, yulang, tex + "\\end{document}\n", yu, 160)
    lines = [line["y"] for line in ref[0]["lines"] if line["key"].startswith("the")]
    if len(lines) != 4 or abs(lines[1] - lines[0] - 2 * (lines[3] - lines[2])) > .1:
        raise ValueError("The two paragraphs no longer exercise the alternate final break")


def check_ams_inked_citations(root, yulang):
    tex = r"""\documentclass{amsart}
\usepackage{xcolor}
\begin{document}
\textcolor{red}{A word in \emph{italic} returns to normal. See \cite{a,b} once.}

An \emph{italic}, the final \emph{word}. A final \emph{case} follows.

\begin{thebibliography}{1}
\bibitem{a} A. Smith.
\bibitem{b} B. Brown.
\end{thebibliography}
\end{document}"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(manuscript::get())

...

\textcolor(255,0,0)[A word in \emph[italic] returns to normal. See \citations[\bibref("a"), \bibref("b")] once.]

An \emph[italic], the final \emph[word]. A final \emph[case] follows.

\reference_list(widest="1", "References"):
    \bibitem("a", "1")A. Smith.

    \bibitem("b", "2")B. Brown.
"""
    source, _, _ = roundtrip_positions(root, yulang, tex, yu, 80)
    if r"\emph{italic} returns" not in source or r"\cite{a,b} once." not in source:
        raise ValueError(source)


def check_end_display_ink(root, yulang):
    # A color pop in vertical mode hides the glue after an AMS display
    # from \addvspace. Two consecutive theorem environments expose it.
    tex = r"""\documentclass{amsart}
\usepackage{xcolor}
\newtheorem{theorem}{Theorem}
\begin{document}
\begin{theorem}\label{first}The first equality is
\[ \textcolor{blue}{x=y.} \]
\end{theorem}
\begin{theorem}\label{second}The other equality is
\[ {\color{red} a=b.} \]
\end{theorem}
The next paragraph has the original color.
\end{document}"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::theorem::*
use std::mark::ams::article::*
use std::mark::print::*
my theorem = newtheorem("Theorem", "theorem", "document")
amsart(manuscript::get())

...

\theorem(ref="first"):
    The first equality is

    \textcolor(0,0,255):
        $$ x=y. $$

\theorem(ref="second"):
    The other equality is

    \textcolor(255,0,0):
        $$ a=b. $$

The next paragraph has the original color.
"""
    numbered = tex.replace(
        r"\[ \textcolor{blue}{x=y.} \]",
        r"\begin{equation*}\textcolor{blue}{x=y.}\tag{H1}\label{prior}\end{equation*}"
    ).replace(
        r"\[ {\color{red} a=b.} \]",
        r"\begin{equation}\textcolor{red}{a=b.}\label{later}\end{equation}"
    )
    labels = yu.replace("$$ x=y. $$", r'$$ x=y. \label("prior") \tag("H1") $$').replace(
        "$$ a=b. $$", "$$:later\n            a=b.\n        $$")
    for ref, doc in ((tex, yu), (numbered, labels)):
        roundtrip_positions(root, yulang, ref, doc, 87)
        for pdf in ("ref.pdf", "article.pdf", "returned.pdf"):
            xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
            chars = list(ET.fromstring(xml).iter("char"))
            for ink, symbol in (("#0000ff", "x𝑥"), ("#ff0000", "a𝑎")):
                text = "".join(ch.get("c") for ch in chars if ch.get("color") == ink)
                if not any(c in text for c in symbol) or "The" in text or "1" in text:
                    raise ValueError((pdf, ink, text))


def check_statement_color(root, yulang):
    tex = r"""\documentclass{amsart}
\usepackage{xcolor}
\newtheorem{theorem}{Theorem}
\begin{document}
\begin{theorem}\label{first}The bound holds.\end{theorem}
{\color{blue}
\begin{proof}
The two cases give
\[ x=y. \]
Thus the bound follows.
\end{proof}
}
\section{Conclusion}
This paragraph has the original color.
\end{document}"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::theorem::*
use std::mark::ams::article::*
use std::mark::print::*
my theorem = newtheorem("Theorem", "theorem", "document")
amsart(manuscript::get())

...

\theorem(ref="first"):
    The bound holds.

\textcolor(0,0,255):
    \proof:
        The two cases give

        $$ x=y. $$

        Thus the bound follows.

# Conclusion

This paragraph has the original color.
"""
    source, _, _ = roundtrip_positions(root, yulang, tex, yu, 98)
    if (source.count(r"\color[RGB]{0,0,255}") != 1
            or "\\begingroup\\color[RGB]{0,0,255}\n\\begin{proof}" not in source
            or "\\end{proof}\n\\endgroup" not in source):
        raise ValueError(source)
    for pdf in ("ref.pdf", "article.pdf", "returned.pdf"):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
        chars = list(ET.fromstring(xml).iter("char"))
        blue = "".join(ch.get("c") for ch in chars if ch.get("color") == "#0000ff")
        if ("Proof" not in blue or "□" not in blue or "Conclusion" in blue
                or not any(c in blue for c in "x𝑥")):
            raise ValueError((pdf, blue))


def check_proof_fill(root, yulang):
    # The final line fits with the square by shrinking the word spaces.
    # A cut on the far side of the fill strands it at the left margin.
    text = "The same estimate follows on the full interval. This proves the claimed bounds."
    tex = TEX[:TEX.index(r"\title")] + r"""\begin{document}
\begin{proof}
We have
\[ a=b. \]
TEXT
\end{proof}

Here is the conclusion.
\end{document}
"""
    yu = "use std::mark::ams::theorem::*\n" + YUMARK[:YUMARK.index(r"\title")] + r"""\proof:
    We have

    $$ a=b. $$

    TEXT

Here is the conclusion.
"""
    roundtrip_positions(root, yulang, tex.replace("TEXT", text), yu.replace("TEXT", text), 86)
    ref = proof_marks(root, "ref.pdf")
    for name in ("article.pdf", "returned.pdf"):
        actual = proof_marks(root, name)
        if (len(ref) != 1 or len(actual) != 1 or
                max(abs(a - b) for a, b in zip(ref[0], actual[0])) > .2):
            raise ValueError((name, ref, actual))


def check_set_tag(root, yulang, right=False):
    # 337.53pt plus 13.99pt for the number and a 10.95pt quad exceeds
    # 360pt. The only shrinkable spaces are inside the two sets.
    tex = TEX[:TEX.index(r"\title")].replace("10pt", "11pt,reqno" if right else "11pt")
    tex += r"""\usepackage[T1]{fontenc}
\usepackage{lmodern}
\begin{document}
Let two fractions determine the constants.
\begin{equation}\label{bounds}
u=\max\{1,k/(n-k)\}^2,\quad v=\min\{1,m/(n-m)\}^2,\quad 0<k<m<n.
\end{equation}
The equation number shares the line with the bounds.
\end{document}
"""
    yu = """use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(size=11, lmodern=true, TAGSmanuscript::get())

...

Let two fractions determine the constants.

$$:bounds
    u=limits("max")fixed(brace.l 1,k slash (n-k) brace.r)^2,
    quad v=limits("min")fixed(brace.l 1,m slash (n-m) brace.r)^2, quad 0<k<m<n.
$$

The equation number shares the line with the bounds.
""".replace("TAGS", 'tags="right", ' if right else "")
    roundtrip_positions(root, yulang, tex, yu, 91)


def check_colons(root, yulang, size=11, lmodern=False):
    # The literal relation uses 5mu on each side and disappears as glue
    # in scripts. A mapping colon retains its explicit skips in scripts.
    tex = TEX[:TEX.index(r"\title")].replace("10pt", f"{size}pt")
    if lmodern:
        tex += "\\usepackage[T1]{fontenc}\\usepackage{lmodern}\n"
    tex += r"""\begin{document}
Define $f:X\to Y$ and $g\colon X\to Y$ on the same space.

Let $U_{1:k}$ and $U_{a\colon b}$ denote two intervals.

Use the sets $\{x:x\in A\}$ and $\{y\colon y\in B\}$ here.
\[ f:X\to Y,\qquad g\colon(X,d)\to Y \]
Take the next maps. Compare $F^{a:b}$ and $G^{a\colon b}$.
\end{document}
"""
    yu = """use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(size=SIZE, lmodern=LM, manuscript::get())

...

Define $ f:X arrow.r Y $ and $ g colon X arrow.r Y $ on the same space.

Let $ U_(1:k) $ and $ U_(a colon b) $ denote two intervals.

Use the sets $ fixed(brace.l x:x in A brace.r) $ and $ fixed(brace.l y colon y in B brace.r) $ here.

$$ f:X arrow.r Y, wide g colon (X,d) arrow.r Y $$

Take the next maps. Compare $ F^(a:b) $ and $ G^(a colon b) $.
""".replace("SIZE", str(size)).replace("LM", str(lmodern).lower())
    source, _, _ = roundtrip_positions(root, yulang, tex, yu, 120)
    if source.count(r"\colon") != 5 or source.count(" : ") != 5:
        raise ValueError(source)


def check_sans_expressions(root, yulang, size, lmodern):
    tex = TEX[:TEX.index(r"\title")].replace("10pt", f"{size}pt")
    if lmodern:
        tex += "\\usepackage[T1]{fontenc}\\usepackage{lmodern}\n"
    tex += r"""\newcommand{\Kw}[1]{\mathsf{#1}}
\begin{document}
Compare $\mathsf{x_i+y}$ and $\mathsf{Cov}$ with $z$.

A map $\mathsf{x_i+\mathcal{P}}$ and a digit $\mathsf{u_{a+2}}$.

Next take $\Kw{x_i+y}$ and $\Kw{x_i+\mathcal{P}}$ with $z$.

An explicit face $\mathsf{x+\mathnormal{y}+\mathbb R}$ and $n$.

Nested $\mathsf{A_{i_{k}}+y}$, $\mathsf{A^{ij}+B_2}$ and $\mathsf{\frac{x_i+\mathcal P}{27}}$.

Letters $\mathsf{XYZ_i+x}$ and $\mathsf{Cov+Map}$. A number $\mathsf{1234}$.

Pairs $\mathsf{AV+To}$ and $\mathsf{f_{i}+Wa}$ with $\Kw{AV+To}$.

Keep $\mathsf{\alpha}$ apart from $\mathsf{alpha}$ and $\mathsf{\sin x+y}$.

Greek $\mathsf{\Gamma_i+\alpha+\Lambda}$ and $\Kw{\Gamma_{\Theta}+x}$ with $\Gamma$.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
my Kw arg = '$sans(\arg;)$
amsart(size=SIZE, manuscript::get())

...

Compare $ sans(x_i+y) $ and $ sans(Cov) $ with $ z $.

A map $ sans(x_i+cal(P)) $ and a digit $ sans(u_(a+2)) $.

Next take $ Kw(x_i+y) $ and $ Kw(x_i+cal(P)) $ with $ z $.

An explicit face $ sans(x+normal(y)+bb(R)) $ and $ n $.

Nested $ sans(A_(i_(k))+y) $, $ sans(A^(i j)+B_2) $ and $ sans(frac(x_i+cal(P),27)) $.

Letters $ sans(X Y Z_i+x) $ and $ sans(Cov+Map) $. A number $ sans(1234) $.

Pairs $ sans(AV+To) $ and $ sans(f_(i)+Wa) $ with $ Kw(A V+T o) $.

Keep $ sans(lr(alpha)) $ apart from $ sans(alpha) $ and $ sans(sin x+y) $.

Greek $ sans(Gamma_i+alpha+Lambda) $ and $ Kw(Gamma_Theta+x) $ with $ Gamma $.
"""
    yu = yu.replace("SIZE", str(size) + (", lmodern=true" if lmodern else ""))
    source, _, _ = roundtrip_positions(root, yulang, tex, yu, 210)
    for term in (r"\mathsf{x_{i} + y}", r"\mathsf{x_{i} + \mathcal{P}}"):
        if source.count(term) != 2:
            raise ValueError(source)
    if r"\mathsf{x + \mathnormal{y} + \mathbb{R}}" not in source:
        raise ValueError(source)



def check_fixed_fences(root, yulang, size, lmodern, mathtools):
    # Compare the visible glyph and the height of the invisible strut.
    # A blank line before a display would change the display skips.
    tex = TEX[:TEX.index(r"\title")].replace("10pt", f"{size}pt")
    if lmodern:
        tex += "\\usepackage[T1]{fontenc}\\usepackage{lmodern}\n"
    if mathtools:
        tex += "\\usepackage{mathtools}\n"
    tex += "\\begin{document}\n"
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::*
amsart(size=SIZE, lmodern=LM, mathtools=MT, manuscript::get())

...

""".replace("SIZE", str(size)).replace("LM", str(lmodern).lower()).replace("MT", str(mathtools).lower())
    for cmd in ("big", "Big", "bigg", "Bigg"):
        tex += (rf"Fix $\{cmd}l(a+b\{cmd}r)$ for the next step." + "\n"
                rf"\[ \{cmd}l(x+y\{cmd}r) \]" + "\n")
        yu += (f"Fix $ {cmd}(paren.l) a+b {cmd}(paren.r) $ for the next step.\n\n"
               f"$$ {cmd}(paren.l) x+y {cmd}(paren.r) $$\n\n")
    tex += (r"Let us group the terms in pairs." + "\n"
            r"\[\underbrace{\bigl(x+y\bigr)}_{n}\]" + "\n"
            r"Write a second pair above." + "\n"
            r"\[\overbrace{x+y}^{n}\]" + "\n"
            r"Let the next pair follow." + "\n"
            r"\end{document}" + "\n")
    yu += ("Let us group the terms in pairs.\n\n"
           "$$ underbrace(big(paren.l) x+y big(paren.r),text=n) $$\n\n"
           "Write a second pair above.\n\n"
           "$$ overbrace(x+y,text=n) $$\n\n"
           "Let the next pair follow.\n")
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 152)
    if mathtools != ("mathtools" in returned):
        raise ValueError("Changed the brace spacing on export")


def check_power_fences(root, yulang, size=11):
    # A script on a scalable pair is attached to the entire box.
    # Compare the outer exponent and the next baseline as well as the ink.
    tex = TEX[:TEX.index(r"\title")].replace("10pt", f"{size}pt")
    tex += r"""\begin{document}
Group the factors in this order.
\[\left(A^{1/2}BA^{1/2}\right)^{1/2}\]
Take $\left(a_i^{1/2}+b_j^3\right)$ and compare $(a^2+b^2)$.

One prime leaves the pair short in $(K^\prime A^{1/2})$.
\[\left[A^2(B^{1/2})\right]\]
Keep $(A^{1/2}BA^{1/2})^{1/2}$ at text height.
\[u^2(v^{1/2})(w^2)\]
The following line measures the depth.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::*
amsart(size=SIZE, manuscript::get())

...

Group the factors in this order.

$$ (A^(1 slash 2)B A^(1 slash 2))^(1 slash 2) $$

Take $ (a_i^(1 slash 2)+b_j^3) $ and compare $ (a^2+b^2) $.

One prime leaves the pair short in $ (K^prime A^(1 slash 2)) $.

$$ [A^2(B^(1 slash 2))] $$

Keep $ fixed((A^(1 slash 2)B A^(1 slash 2)))^(1 slash 2) $ at text height.

$$ u^2(v^(1 slash 2))(w^2) $$

The following line measures the depth.
""".replace("SIZE", str(size))
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 139)
    if (returned.count(r"\left(") != 2 or returned.count(r"\right)") != 2
            or returned.count(r"\left[") != 1 or returned.count(r"\right]") != 1):
        raise ValueError("Changed the scope of scalable power fences")


def check_tall_pairs(root, yulang, size=11):
    # A raised pair in a row is Inner. Function calls suppress only the
    # leading space. A fixed pair or a scripted group behaves differently.
    # In the inline test a row boundary before |L| must clear prior height.
    tex = TEX[:TEX.index(r"\title")].replace("10pt", f"{size}pt")
    tex += r"""\usepackage{amssymb}
\begin{document}
Compare these coefficients and round the sum.
\[T_r(c)_a=\left\lfloor\frac{ar+c_a}{p}\right\rfloor,\qquad w_a(c,r)=\binom{(ar+c_a)\bmod p}{r}\in\mathbb F_p\]
\[A\left\lceil\frac{a}{p}\right\rceil B,\qquad C\left\lfloor\frac{b}{p}\right\rfloor D.\]
\[A\lceil\frac{a}{p}\rceil B,\qquad C\lfloor\frac{b}{p}\rfloor D.\]
\[A\lceil x\rceil B,\qquad C\lfloor y\rfloor D.\]
\[f\mathopen{}\left(\frac{x}{z}\right)Y,\qquad A\left[\frac{a}{b}\right]B.\]
\[f_i\mathopen{}\left(\frac{x}{y}\right)A,\qquad 2\left(\frac{a}{b}\right)B.\]
\[m_s\left(\frac{a}{b}\right)X,\qquad m_s\left(x\right)Y,\qquad m_s(x)Z.\]
\[\sup_{x\in X}\lvert h\left(\frac{a}{b}\right)-x\rvert < D.\]
\[\int_0^1\lvert f(t)\rvert^2\,dt = A,\qquad \int_0^1 t\,dt = B.\]
\[\sup_{x\in X}\left|h(x)-x\right|=A,\qquad \sup_{x\in X}\lvert h(x)-x\rvert=B.\]
Compare $\sin\lvert x-y\rvert=A$ to $\sin\left|x-y\right|=B$.
\[X{\left(\frac{x}{z}\right)}^2Y,\qquad C{\left\lfloor\frac{a}{p}\right\rfloor}_k D.\]
The last sum $\sum_i(\binom{a_in}{2}-\binom{b_in}{2})=T$ uses ordinary parentheses.

Keep $|L|\delta$ and $\ell_L(1)\le\ell_L(1-\nu(B))+|L|\delta$ close.
\[D(Y;k)=\inf\{r>0\mid\underline{\mathrm{diam}}(Y)\le r\}.\]
Now consider the next integer.

We now evaluate the difference of the two coefficients by computing $(\binom{a}{k}-\binom{b}{k}-\binom{c}{k})$ explicitly.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::{*, binom}
amsart(size=SIZE, manuscript::get())

...

Compare these coefficients and round the sum.

$$ T_r(c)_a=lr(floor.l frac(a r+c_a,p) floor.r),wide w_a(c,r)=binom((a r+c_a) bmod p,r) in bb(F)_p $$

$$ A lr(ceil.l frac(a,p) ceil.r) B,wide C lr(floor.l frac(b,p) floor.r) D. $$

$$ A fixed(ceil.l frac(a,p) ceil.r) B,wide C fixed(floor.l frac(b,p) floor.r) D. $$

$$ A lr(ceil.l x ceil.r) B,wide C lr(floor.l y floor.r) D. $$

$$ f(frac(x,z))Y,wide A[frac(a,b)]B. $$

$$ f_i(frac(x,y))A,wide 2(frac(a,b))B. $$

$$ m_s lr((frac(a,b)))X,wide m_s lr((x))Y,wide m_s(x)Z. $$

$$ limits("sup")_(x in X) fixed(| h lr((frac(a,b)))-x |) < D. $$

$$ integral_0^1 abs(f(t))^2 thin d t=A,wide integral_0^1 t thin d t=B. $$

$$ limits("sup")_(x in X) lr(| h(x)-x |)=A,wide limits("sup")_(x in X) abs(h(x)-x)=B. $$

Compare $ op("sin") abs(x-y)=A $ to $ op("sin") lr(| x-y |)=B $.

$$ X(frac(x,z))^2 Y,wide C lr(floor.l frac(a,p) floor.r)_k D. $$

The last sum $ sum_i fixed((binom(a_i n,2)-binom(b_i n,2)))=T $ uses ordinary parentheses.

Keep $ |L|delta $ and $ ell_L(1) <= ell_L(1-nu (B))+|L|delta $ close.

$$ D(Y;k)=limits("inf")fixed(brace.l r>0 mid underline(upright(diam))(Y) <= r brace.r). $$

Now consider the next integer.

We now evaluate the difference of the two coefficients by computing $ fixed((binom(a,k)-binom(b,k)-binom(c,k))) $ explicitly.
""".replace("SIZE", str(size))
    source, ref, _ = roundtrip_positions(root, yulang, tex, yu, 275)
    # At 11pt TeX breaks after the first minus. Each coefficient is
    # atomic, but the parentheses alone do not prevent a line break.
    if size == 11:
        assert any(line["key"] == "bc" for line in ref[0]["lines"])
    assert source.count(r"\mathopen{}\left(") == 2
    assert r"\left\lfloor" in source and r"\lceil\frac" in source
    assert r"\inf \{" in source


def check_congruences(root, yulang, size=10):
    tex = TEX[:TEX.index(r"\title")].replace("10pt", f"{size}pt")
    tex += r"""\usepackage{amssymb}
\begin{document}
Compare $x\bmod n$ with $z_{a\bmod p}$ and $(x+1)\bmod(n+1)$.
\[x\bmod\mathbb{Z}^m\]
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::{*, brack, pmod, pod, modulo}
amsart(size=SIZE, manuscript::get())

...

Compare $ x bmod n $ with $ z_(a bmod p) $ and $ (x+1) bmod (n+1) $.

$$ x bmod bb(Z)^m $$

""".replace("SIZE", str(size))
    for command, suffix in [(r"\pmod{p^2}", "pmod(p^2)"),
                            (r"\pod{p}", "pod(p)"),
                            (r"\mod{n}", "modulo(n)")]:
        tex += r"Fix the residues $a\equiv b" + command + "$ and the modulus.\n"
        yu += "Fix the residues $ a equiv b " + suffix + " $ and the modulus.\n\n"
        tex += r"\[ a\equiv b" + command + "\\]\n"
        yu += "$$ a equiv b " + suffix + " $$\n\n"
    # At 10pt the 900 penalty permits a break immediately after mod.
    # The right kern must vanish at that break, and stay rigid otherwise.
    lead = "To compare the given terms in the two expressions compute the residue of "
    tex += lead + r"$x\bmod p_1 p_2 p_3 p_4 p_5$ and continue." + "\n\n"
    yu += lead + "$ x bmod p_1 p_2 p_3 p_4 p_5 $ and continue.\n\n"
    tex += r"""Let $ {n\brack k}_q$ be given.
\[\frac{{n\brack k}_q}{{n\brack r}_q{r\brack k}_q}=A.\]
Write the next coefficient.
\end{document}
"""
    yu += """Let $ brack(n,k)_q $ be given.

$$ frac(brack(n,k)_q,brack(n,r)_q brack(r,k)_q)=A. $$

Write the next coefficient.
"""
    returned, ref, _ = roundtrip_positions(root, yulang, tex, yu, 264)
    if size == 10 and not any(line["key"].endswith("xmod") for line in ref[0]["lines"]):
        raise ValueError("The congruence example did not exercise a break after mod")
    if returned.count(r"\bmod") != 5:
        raise ValueError("Binary modulus lost its class in returned article")
    for command in (r"\pmod{", r"\pod{", r"\mod{", r"\genfrac{[}{]}{0pt}{}"):
        if command not in returned:
            raise ValueError(f"Missing {command} in returned article")


def check_opening_display(root, yulang, size, kind):
    # Before the first display TeX inserts an empty line with topskip.
    # A left tag and an alignment force a full display skip. A tall sum
    # needs lineskip and a right tag allows the short skips.
    tags = ',reqno' if kind == "right" else ''
    tex = TEX[:TEX.index(r"\title")].replace("10pt", f"{size}pt{tags}")
    tex += "\\begin{document}\n"
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::*
amsart(size=SIZE, manuscript::get())

...

""".replace("SIZE", str(size))
    if kind == "right":
        yu = yu.replace("amsart(", 'amsart(tags="right", ')
    if kind == "tall":
        tex += r"\[\frac{x+y}{x-y}=\sum_{i=1}^n a_i\]"
        yu += "$$ frac(x+y,x-y)=sum_(i=1)^n a_i $$"
    elif kind == "rows":
        tex += r"\begin{align*}x&=y\\a&=b\end{align*}"
        yu += r"""$$
    x & =y \
    a & =b
$$"""
    elif kind == "plain":
        tex += r"\[x=y\]"
        yu += "$$ x=y $$"
    else:
        tex += r"\begin{equation}x=y\tag{5.1}\end{equation}"
        yu += r'$$ x=y \tag("5.1") $$'
    tail = ("The identity gives the first condition. We now apply the same estimate "
            "to the remaining terms.\n")
    tex += "\n" + tail + "\\end{document}\n"
    yu += "\n\n" + tail
    roundtrip_positions(root, yulang, tex, yu, 72)


def check_vertical_displays(root, yulang, size=10):
    tex = r"""\documentclass[SIZEpt]{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
\section{Statement}
\[ x+y=z. \]
Write down a consequence of this equation.
\section{A longer expression}
\[ \frac{a+b}{c+d}=\sum_{i=1}^n a_i. \]
Write down the resulting identity.
\section{Two lines}
\begin{align*}
 x&\equiv y \pmod n,\\
 a&\equiv b \pmod {p^2}.
\end{align*}
Write down both congruences.

\[ a+b=c. \]

\[ x+y=z. \]
The next display continues this sentence
\[ p+q=r. \]
Here the alignment opens a paragraph.

\begin{align*}
 a&=b,\\
 c&=d.
\end{align*}
These equations have the same value.
\end{document}
""".replace("SIZE", str(size))
    yu = r"""use std::mark::typeset::*
use std::mark::*
use std::mark::ams::article::*
use std::mark::ams::math::{*, pmod}
amsart(size=SIZE, manuscript::get())

...

# Statement

$$ x+y=z. $$

Write down a consequence of this equation.

# A longer expression

$$ frac(a+b,c+d)=sum_(i=1)^n a_i. $$

Write down the resulting identity.

# Two lines

$$
    x & equiv y pmod(n), \
    a & equiv b pmod(p^2).
$$

Write down both congruences.

\new_paragraph()

$$ a+b=c. $$

\new_paragraph()

$$ x+y=z. $$

The next display continues this sentence

$$ p+q=r. $$

Here the alignment opens a paragraph.

\new_paragraph()

$$
    a & =b, \
    c & =d.
$$

These equations have the same value.
""".replace("SIZE", str(size))
    return roundtrip_positions(root, yulang, tex, yu, 80, project=text_lines)


def check_paragraph_table(root, yulang):
    tex = r"""\documentclass{amsart}
\usepackage{booktabs,array}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
First paragraph.

\begin{table}[ht]
\centering\small
\setlength{\tabcolsep}{2pt}
\renewcommand{\arraystretch}{1.15}
\begin{tabular}{@{}p{.18\textwidth}p{.15\textwidth}@{}}
\toprule
\raggedright Range & \raggedright Value \tabularnewline
\midrule
\raggedright $\beta_n\to+\infty$, $n/(n+2\beta_n)\to q^2$ & \raggedright a linear radial potential \tabularnewline
\bottomrule
\end{tabular}
\end{table}

Second paragraph.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::tabular::{*, table, row}
use std::mark::print::*
amsart(manuscript::get())

...

First paragraph.

\table_block(place="ht"):
    \table(size=9, padding=2, left=0, right=0, stretch=1.15, grid=true)[l:18%,l:15%]:
        \row(above="top")[Range & Value]

        \row(above="mid", below="bottom")[$ beta_n ->+infinity $, $ n slash (n+2 beta_n) -> q^2 $ & a linear radial potential]

Second paragraph.
"""
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 55)
    if returned.count(r">{\raggedright\arraybackslash}p") != 2:
        raise ValueError("Missing paragraph column alignment")



def check_narrow_table(root, yulang):
    # Each word fits alone. A p column uses \sloppy, so the first
    # line may contain a single word with no stretchable space.
    tex = r"""\documentclass{amsart}
\usepackage{float,array}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
See the following comparison.

\begin{table}[H]
\centering\small
\setlength{\tabcolsep}{3pt}
\begin{tabular}{@{}p{.2\textwidth}p{.09\textwidth}p{.2\textwidth}@{}}
\hline
Family & Critical scale & Estimate \\
\hline
Control & One & Final value \\
\hline
\end{tabular}
\end{table}

The last line follows this table.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::tabular::{*, table, row}
use std::mark::print::*
amsart(manuscript::get())

...

See the following comparison.

\table_block(place="H"):
    \table(size=9, padding=3, left=0, right=0)[20%,9%,20%]:
        \row(above="line")[Family & Critical scale & Estimate]

        \row(above="line", below="line")[Control & One & Final value]

The last line follows this table.
"""
    roundtrip_positions(root, yulang, tex, yu, 72)


def check_item_terms(root, tool):
    tex = r"""\documentclass{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
Each function satisfies the following conditions.
\begin{enumerate}
\item The first value is positive.
\item[\textbf{Q.}] Is the second value positive?
\par\noindent\textbf{A.} We give an answer in the following argument.
\item The second value is negative.
\item[Case $x$] Consider the second interval.
\item The last value is zero.
\end{enumerate}

The proof continues here.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(manuscript::get())
...

Each function satisfies the following conditions.

\enumerate:
    1. The first value is positive.

    - \term[\strong[Q.]] Is the second value positive?

    \noindent()

    \strong[A.] We give an answer in the following argument.

    2. The second value is negative.

    - \term[Case $ x $] Consider the second interval.

    3. The last value is zero.

The proof continues here.
"""
    printed, _, _ = roundtrip_positions(root, tool, tex, yu, 180)
    for mark in [r"\item[\textbf{Q.}]", r"\item[Case $ x $]", r"\item The last value"]:
        if mark not in printed:
            raise ValueError(printed)


def check_item_microtype(root, tool):
    # The label sits in a separate box. The first F of the italic body
    # protrudes into \labelsep, even when a display precedes the item.
    short = "For the first interval we use a fixed scale."
    long = (
        "For each positive integer, choose the first interval that contains "
        "the point and record its diameter. Repeat this construction at every "
        "scale and compare the resulting sequence of nested intervals."
    )
    tex = r"""\documentclass{amsart}
\usepackage[T1]{fontenc}
\usepackage{lmodern,microtype,enumitem}
\newtheorem{lemma}{Lemma}[section]
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
\begin{lemma}
We consider the following cases.
\begin{enumerate}[leftmargin=2em]
\item[(a)] """ + short + r"""
\[ x=y. \]
\item[(b)] """ + long + r"""
\end{enumerate}
\end{lemma}
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::theorem::*
use std::mark::print::*
my lemma = newtheorem("Lemma", "lemma", "section")
amsart(lmodern=true, microtype=true, manuscript::get())

...

\lemma:
    We consider the following cases.

    \enumerate(margin=2):
        - \term[(a)] """ + short + r"""

        $$ x=y. $$

        - \term[(b)] """ + long + "\n"
    def item_starts(pages):
        return [dict(page, lines=[line for line in page["lines"]
                                  if line["key"].startswith(("afor", "bfor"))])
                for page in pages]

    roundtrip_positions(root, tool, tex, yu, 90, project=item_starts)


def check_split_equation(root, tool):
    tex = r"""\documentclass[reqno]{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
Here,
\begin{equation}\label{eq_pair}\begin{split}x&=a\\&=b\end{split}\end{equation}
Again,
\begin{equation}\label{eq_next}\begin{aligned}x&=a\\&=b\end{aligned}\end{equation}
Finally,
\[\begin{split}y+z\\&=d\end{split}\tag{QM}\]
This completes the proof.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(tags="right", manuscript::get())
...

Here,
$$:eq_pair
    split(x & =a; & =b)
$$
Again,
$$:eq_next
    aligned(x & =a; & =b)
$$
Finally,
$$ split(y+z; & =d) \tag("QM") $$
This completes the proof.
"""
    source, _, _ = roundtrip_positions(root, tool, tex, yu, 50)
    for mark in [r"\begin{split}", r"\begin{aligned}", r"\end{split}\tag{QM}"]:
        if mark not in source:
            raise ValueError(source)


def check_ams_relations(root, tool):
    tex = r"""\documentclass{amsart}
\usepackage{amssymb}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
Compare $X\perp Y$, $X\bot Y$ and $X^\perp\perp\bot$ with $a\top b$.
\[
  A\Subset B\Supset C\quad A\Vdash B\nvdash C
\]
\[
  a\because b\therefore c\quad x\blacktriangleleft y\blacktriangleright z
\]
\[
  X\dagger Y\ddagger Z\quad a\models b
\]
This concludes the argument.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(manuscript::get())
...

Compare $ X perp Y $, $ X bot Y $ and $ X^perp perp bot $ with $ a top b $.
$$ A subset.double B supset.double C quad A forces B tack.r.not C $$
$$ a because b therefore c quad x triangle.filled.l y triangle.filled.r z $$
$$ X dagger Y dagger.double Z quad a models b $$
This concludes the argument.
"""
    returned, _, _ = roundtrip_positions(root, tool, tex, yu, 60)
    for mark in [r"\perp", r"\bot", r"\top", r"\Subset", r"\Supset"]:
        if mark not in returned:
            raise ValueError(returned)


def check_list_points(root, yulang):
    tex = r"""\documentclass[11pt]{amsart}
\usepackage{enumitem}
\setlist[enumerate]{leftmargin=2em,itemsep=3pt,topsep=5pt}
\newtheorem{result}{Result}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
Each function satisfies all the following conditions.
\begin{enumerate}
\item The first value is positive.
\item The second value is negative.
\begin{enumerate}[leftmargin=21pt,itemsep=2.5pt,topsep=1pt]
\item The values stay positive on the first interval.
\item The values stay negative on the second interval.
\end{enumerate}
\end{enumerate}
\begin{result}
The same dimensions are in effect here.
\begin{enumerate}
\item The first estimate holds for every finite interval.
\item The second estimate follows immediately.
\end{enumerate}
\end{result}

The argument does not depend on the choice of interval.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::theorem::*
my result = newtheorem("Result", "result", "document")
amsart(size=11, manuscript::get())

...

Each function satisfies all the following conditions.

\enumerate(margin=2, spacing_pt=3, around_pt=5):
    1. The first value is positive.

    2. The second value is negative.

    \enumerate(margin_pt=21, spacing_pt=2.5, around_pt=1):
        1. The values stay positive on the first interval.

        2. The values stay negative on the second interval.

\result:
    The same dimensions are in effect here.

    \enumerate(margin=2, spacing_pt=3, around_pt=5):
        1. The first estimate holds for every finite interval.

        2. The second estimate follows immediately.

The argument does not depend on the choice of interval.
"""
    printed, _, _ = roundtrip_positions(root, yulang, tex, yu, 180)
    if printed.count("leftmargin=2em,topsep=5pt,itemsep=3pt") != 2:
        raise ValueError("Lost mixed list units")
    if "leftmargin=21pt,topsep=1pt,itemsep=2.5pt" not in printed:
        raise ValueError("Lost absolute list lengths")


def check_table_row_alignment(root, yulang):
    tex = r"""\documentclass{amsart}
\usepackage{booktabs,array}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
Before.

\begin{table}[ht]
\centering\small
\renewcommand{\arraystretch}{1.15}
\begin{tabular}{@{}p{.25\textwidth}p{.31\textwidth}p{.31\textwidth}@{}}
\toprule
\raggedright Feature & \raggedright Distribution in finite products & \raggedright Model \tabularnewline
\midrule
Height & symmetric & directed \\
\raggedleft Size & \centering First & Forward \\
 & \raggedleft Simplices & North\\
\centering Flow & & East\\
\raggedleft Other & lower & \\
\bottomrule
\end{tabular}
\caption{The caption below the last line.}\label{tab}
\end{table}

After.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::tabular::{*, table, row, cells, cell, aligned_cell}
use std::mark::print::*
amsart(manuscript::get())

...

Before.

\table_block(place="ht"):
    \table(size=9, left=0, right=0, stretch=1.15, grid=true)[25%,31%,31%]:
        \row(above="top", align="left")[Feature & Distribution in finite products & Model]

        \row(above="mid")[Height & symmetric & directed]

        \cells:
            \aligned_cell("right")

            Size

            \aligned_cell("center")

            First

            \cell()

            Forward

        \cells:
            \cell()

            \aligned_cell("right")

            Simplices

            \cell()

            North

        \cells:
            \aligned_cell("center")

            Flow

            \cell()

            \cell()

            East

        \cells(below="bottom"):
            \aligned_cell("right")

            Other

            \cell()

            lower

            \cell()

    \tablecaption(ref="tab"):
        The caption below the last line.

After.
"""
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 100)
    if returned.count(r"\raggedright") != 3 or r"\raggedleft Size & \centering First & Forward" not in returned:
        raise ValueError("Missing cell or row alignment")


def check_citation_brackets(root, yulang):
    (root / "refs.bib").write_text("@misc{one, title={The first book}}\n")
    tex = r"""\documentclass{amsart}
\usepackage{xcolor}
\usepackage[hidelinks]{hyperref}
\begin{document}
See \cite[{{Part [A]}}]{one} and \cite[{{\textcolor[RGB]{0,0,255}{Lemma 1} and Part 2}}]{one}.
\bibliographystyle{amsplain}
\begin{thebibliography}{1}
\bibitem{one} \textit{The first book}.
\end{thebibliography}
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::bibliography::*
use std::mark::print::*
amsart(manuscript::get())

...

See \bib_at("one", "Part [A]") and \bib_note("one")[\textcolor(0,0,255)[Lemma 1] and Part 2].

\bibtex("amsplain", "refs.bib")
"""
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 37)
    if returned.count(r"\cite[{{") != 2 or r"\textcolor[RGB]" not in returned:
        raise ValueError(returned)


def check_bib_math(root, yulang):
    (root / "refs.bib").write_text(r"""@article{one,
  author = {Green, Anna}, title = {The {$L_{p}$} norm},
  journal = {Math. Notes}, volume = {3}, year = {2022}, pages = {11--18}}
@misc{two, author = {White, Carol}, title = {An {$x$}--{$y$} estimate}}
""")
    tex = r"""\documentclass{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\usepackage[hidelinks]{hyperref}
\begin{document}
Compare \cite{one} with \cite{two}.
\bibliographystyle{amsplain}
\begin{thebibliography}{2}
\bibitem{one} Anna Green, \emph{The $L_{p}$ norm}, Math. Notes \textbf{3} (2022), 11--18.
\bibitem{two} Carol White, \emph{An $x$--$y$ estimate}.
\end{thebibliography}
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::bibliography::*
amsart(manuscript::get())

...

Compare \bib("one") with \bib("two").

\bibtex("amsplain", "refs.bib")
"""
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 70)
    assert returned.count(r"\emph{") == 2 and r"\textbackslash" not in returned


def check_same_author(root, yulang):
    # The first cited work can be the *last* by the same author in
    # print. An uncited record must not suppress the first name.
    (root / "refs.bib").write_text(r"""@misc{last, author={Green, Anna May}, title={Third book}}
@misc{unused, author={Green, Anna May}, title={A hidden book}}
@misc{next, author={Green, Anne May}, title={Another book}}
@misc{first, author={Green, Anna May}, title={First book}}
@misc{mid, author={Green, Anna May}, title={Second book}}
""")
    tex = r"""\documentclass{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\usepackage[hidelinks]{hyperref}
\begin{document}
Compare \cite{last}, \cite{next}, \cite{mid} and \cite{first}.
\bibliographystyle{amsplain}
\begin{thebibliography}{4}
\bibitem{first} Anna~May Green, \emph{First book}.
\bibitem{mid} \bysame, \emph{Second book}.
\bibitem{last} \bysame, \emph{Third book}.
\bibitem{next} Anne~May Green, \emph{Another book}.
\end{thebibliography}
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::bibliography::*
amsart(manuscript::get())

...

Compare \bib("last"), \bib("next"), \bib("mid") and \bib("first").

\bibtex("amsplain", "refs.bib")
"""
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 80)
    assert returned.count(r"\bysame,") == 2
    assert r"\bibitem{mid} \bysame," in returned and r"\bibitem{last} \bysame," in returned
    assert "hidden book" not in returned
    ref = horizontal_rules(root, "ref.pdf")
    assert len(ref) == 2
    for pdf in ("article.pdf", "returned.pdf"):
        got = horizontal_rules(root, pdf)
        if len(got) != 2 or any(abs(a-b) > .03 for r, g in zip(ref, got) for a, b in zip(r, g)):
            raise ValueError((pdf, ref, got))

    # A journal can explicitly replace the rule with a tied name.
    custom = r"\renewcommand{\bysame}{A.~Green}"
    tex = tex.replace(r"\begin{document}", custom + "\n" + r"\begin{document}")
    yu = yu.replace(r"\bibtex(", '\\bibtex(bysame="A.\u00a0Green", ')
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 90)
    assert custom in returned and returned.count(r"\bysame,") == 2
    assert not horizontal_rules(root, "article.pdf")


def check_bib_stretch(root, yulang):
    # The unbreakable identifier should start a second line. amsart's
    # bibliography accepts a loose first line instead of overrunning.
    (root / "refs.bib").write_text(r"""@misc{one,
  author = {North, A.}, title = {A simple proof of the estimate for widths of bounded intervals},
  year = {2025}, note = {ID:2025.01234567}}
""")
    tex = r"""\documentclass{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\usepackage[hidelinks]{hyperref}
\begin{document}
See \cite{one} for an estimate.
\bibliographystyle{amsplain}
\begin{thebibliography}{1}
\bibitem{one} A.~North, \emph{A simple proof of the estimate for widths of bounded intervals}, 2025, ID:2025.01234567.
\end{thebibliography}
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::bibliography::*
amsart(manuscript::get())

...

See \bib("one") for an estimate.

\bibtex("amsplain", "refs.bib")
"""
    _, ref, _ = roundtrip_positions(root, yulang, tex, yu, 94)
    assert any(line["key"] == "id202501234567" for line in ref[0]["lines"])


def check_numeric_bibliography(root, yulang):
    (root / "refs.bib").write_text("@misc{one, title={The first book}}\n@misc{two, title={The second book}}\n")
    tex = r"""\documentclass{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\usepackage[hidelinks]{hyperref}
\begin{document}
See \cite{one} and \cite[Part 2]{two} for the details.
\bibliographystyle{amsplain}
\begin{thebibliography}{2}
\bibitem{one} \textit{The first book}.
\bibitem{two} \textit{The second book}.
\end{thebibliography}
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::bibliography::*
amsart(manuscript::get())

...

See \bib("one") and \bib_at("two", "Part 2") for the details.

\bibtex("amsplain", "refs.bib")
"""
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 50)
    if r"\bibliographystyle{amsplain}" not in returned:
        raise ValueError("Missing bibliography style")
    for name in ("article.pdf", "returned.pdf"):
        text = run(root, "mutool", "draw", "-q", "-F", "txt", "-o", "-", name).decode()
        if "[1] and [2, Part 2]" not in text or "1. The" not in text:
            raise ValueError((name, text))


def check_tjm(root, yulang):
    # Reference output of the journal style. The manuscript retains the
    # live database, while the exported TeX needs no external style file.
    (root / "refs.bib").write_text(r"""@book{b, author={Brown, Carl David}, title={Open Sets},
  series={Notes in Mathematics}, volume={32}, publisher={Press},
  address={Paris}, year={2021}, edition={2}, note={An example}}
@article{a, author={Adams, Anne and Fisher, Bob}, title={Open Maps and Closed Sets},
  journal={J. Topol.}, volume={18}, number={3}, year={2024}, pages={11--16}}
@article{c, author={Smith, Eve}, title={A Theory of Sets}, journal={J. Math.},
  volume={6}, year={2025}, eid={e42}, note={{NASA} data}}
""")
    tex = r"""\documentclass{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\usepackage[hidelinks]{hyperref}
\begin{document}
See \cite{b} and \cite{a}, then \cite{c}.
\begin{thebibliography}{3}
\bibitem{a} Adams, A. and Fisher, B., Open Maps and Closed Sets, J. Topol. 18 (2024), 11--16.
\bibitem{b} Brown, C.~D., Open Sets, volume~32 of {\em Notes in Mathematics\/}, Press, Paris, second edition, 2021, an example.
\bibitem{c} Smith, E., A Theory of Sets, J. Math. 6 (2025), e42, NASA data.
\end{thebibliography}
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::bibliography::*
amsart(manuscript::get())

...

See \bib("b") and \bib("a"), then \bib("c").

\bibtex("tjm", "refs.bib")
"""
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 184)
    if returned.count(r"\bibitem") != 3 or r"\bibliographystyle" in returned:
        raise ValueError("Expected three standalone bibliography entries")


def check_address(root, yulang, size=10):
    tex = r"""\documentclass[SIZEpt]{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\address{School of Science, Example City}
\email{a.writer@example.org}
\begin{document}
We close with two references.
\begin{thebibliography}{9}
\bibitem{one} A. Young, A first example.
\bibitem{two} B. Spring, A second example.
\end{thebibliography}
\end{document}
""".replace("SIZE", str(size))
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(size=SIZE, manuscript::get())

...

\address: School of Science, Example City

\email: a.writer@example.org

We close with two references.

\reference_list(widest="9", "References"):
    \bibitem("one", "1")A. Young, A first example.

    \bibitem("two", "2")B. Spring, A second example.
""".replace("SIZE", str(size))
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 114)
    if r"\address{" not in returned or r"\email{" not in returned:
        raise ValueError("Expected the address and email to remain in the preamble")


def check_last_item(root, yulang, extra):
    tex = r"""\documentclass{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(manuscript::get())

...

"""
    # With the default AMS line spacing, the last list penalty falls at 584.4pt. The forced eject
    # exceeds 587pt after adding the last depth and the list glue.
    tex += rf"\enlargethispage{{{extra}pt}}" + "\n"
    yu += f"\\enlarge_page(points={extra})\n\n"
    lines = "".join(f"Sample line number {i}.\n\n" for i in range(45))
    tex += lines + r"""\begin{thebibliography}{9}
\bibitem{one} A. Young, A first example.
\bibitem{two} B. Spring, A second example.
\end{thebibliography}
\end{document}
"""
    yu += lines + r"""\reference_list(widest="9", "References"):
    \bibitem("one", "1")A. Young, A first example.

    \bibitem("two", "2")B. Spring, A second example.
"""
    _, reference, _ = roundtrip_positions(root, yulang, tex, yu, 700)
    if len(reference) != (2 if extra == 0 else 1):
        raise ValueError("Fixture did not exercise the final list break")


def check_page_height(root, yulang, amount, unit, compact):
    # Place the request well inside the first page. Subsequent sheets
    # retain the ordinary height even after the first break moves.
    tex = r"""\documentclass[10pt]{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(manuscript::get())

...

"""
    dim = r"\baselineskip" if unit == "lines" else "pt"
    cmd = r"\enlargethispage" + ("*" if compact else "") + "{" + amount + dim + "}"
    for i in range(98):
        if i == 16:
            tex += cmd + "\n"
            mode = "compact=true, " if compact else ""
            yu += f"\\enlarge_page({mode}{unit}={amount})\n\n"
        line = f"Sample line number {i}.\n\n"
        tex += line
        yu += line
    tex += "\\end{document}\n"
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 1200)
    if cmd not in returned:
        raise ValueError(f"Lost page adjustment {cmd}")


def check_appendix_contents(root, yulang):
    tex = r"""\documentclass{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\usepackage[hidelinks]{hyperref}
\begin{document}
\tableofcontents
\section{Main text}
The proof is in Appendix~\ref{proof}.
\appendix
\section{Details}\label{proof}
First statement.
\subsection{Bounds}
Second statement.
\section{More details}
Last statement.
\section*{Acknowledgments}
Thank you.
\begin{thebibliography}{1}
\bibitem{source} A. Author. A title.
\end{thebibliography}
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::bibliography::*
use std::mark::print::*
amsart(manuscript::get())

...

\contents(depth=2)()

# Main text

The proof is in Appendix \number_ref:proof;.

\appendix("section")

#:proof Details

First statement.

## Bounds

Second statement.

# More details

Last statement.

\section_title[Acknowledgments]

Thank you.

\reference_list(widest="1", "References"):
    \bibitem("source", "1")A. Author. A title.
"""
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 140)
    if returned.count(r"\appendix") != 1 or returned.count(r"\begin{thebibliography}") != 1:
        raise ValueError("Expected one appendix transition and one bibliography")
    def titles(name):
        output = run(root, "mutool", "show", name, "outline").decode()
        return [line.split('"')[1] for line in output.splitlines() if '"' in line]

    expected = titles("ref.pdf")
    if len(expected) != 6:
        raise ValueError(expected)
    for name in ("article.pdf", "returned.pdf"):
        if titles(name) != expected:
            raise ValueError((name, expected, titles(name)))


def check_starred_labels(root, yulang):
    # Unlike the printed heading, the label on a starred statement
    # inherits the counter of the surrounding section or subsection.
    tex = r"""\documentclass{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\usepackage[hidelinks]{hyperref}
\usepackage{cleveref}
\theoremstyle{definition}
\newtheorem*{definition*}{Definition}
\newtheorem{definition}{Definition}[section]
\begin{document}
See \Cref{first} and \Cref{late}.

\section{Conventions}

\begin{definition*}\label{first}
Choose a scale.
\end{definition*}

\begin{definition}\label{second}
Fix a point.
\end{definition}

Compare \cref{first} and \cref{second}. The first label is \ref{first}.

\subsection{Subsets}

\begin{definition*}\label{late}
Choose a subset.
\end{definition*}

\section{Consequences}

See \Cref{first}, \Cref{second}, and \Cref{late}. The last label is \ref{late}.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*

my free = newtheorem(style="definition", "Definition", "definition*", "unnumbered")
my counted = newtheorem(style="definition", "Definition", "definition", "section")
amsart(manuscript::get())

...

See \Cref:first; and \Cref:late;.

# Conventions

\free(ref="first"):
    Choose a scale.

\counted(ref="second"):
    Fix a point.

Compare \cref:first; and \cref:second;. The first label is \number_ref:first;.

## Subsets

\free(ref="late"):
    Choose a subset.

# Consequences

See \Cref:first;, \Cref:second;, and \Cref:late;. The last label is \number_ref:late;.
"""
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 220)
    for command in (r"\newtheorem*{definition*}{Definition}", r"\begin{definition*}\label{first}",
                    r"\newtheorem{definition}{Definition}[section]", r"\Cref{late}"):
        if command not in returned:
            raise ValueError(("starred label", command))
    print("AMS starred statement and numbered sibling with forward references OK")


def check_array_styles(root, yulang):
    # cases and matrix start cells in text style, aligned in display
    # style. Keep the explicit display in the last matrix cell and an
    # empty left column in each continuation of the inner alignment.
    # In smallmatrix, short and tall rows exercise both baseline and
    # minimum clearance. Only the outer spaces shrink in a subscript.
    # mathtools gives the five fenced variants Open and Close edges.
    # Ordinary \left...\right keeps its Inner spacing before punctuation.
    tex = r"""\documentclass[11pt]{amsart}
\usepackage{mathtools}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
For a pair of compact rows,
\[
 F(p)=\begin{cases}
(\sum_{i=1}^n\sigma_i^{2p/(2-p)})^{-(2-p)/p},&1\leq p<2,\\
(\max_{1\leq i\leq n}\sigma_i^2)^{-1},&2\leq p\leq\infty.
\end{cases}
\]
A matrix uses the same strut.
\[
 \begin{bmatrix} \sum_{i=1}^n i & \max_{j} x_j \\ 0 & x \end{bmatrix}
\]
The style can also be chosen explicitly.
\[
 \begin{pmatrix} \displaystyle\sum_{i=1}^n i & x \\ 0 & 1 \end{pmatrix}
\]
Take $\begin{smallmatrix}u&v\\x&y\end{smallmatrix}$ and
$\sin\begin{psmallmatrix}a&b\\c&d\end{psmallmatrix}_x A$ as blocks.
\[
 A_{\begin{smallmatrix}1&2\\3&4\end{smallmatrix}}
 = \begin{smallmatrix}r&\frac{u}{v}\\w&z\end{smallmatrix}.
\]
\[
 R=\left(\begin{smallmatrix}\cos\theta&-\sin\theta\\
              \sin\theta&\cos\theta\end{smallmatrix}\right).
\]
\[
 \begin{psmallmatrix}a&b\\c&d\end{psmallmatrix}\quad
 \begin{bsmallmatrix}a&b\\c&d\end{bsmallmatrix}\quad
 \begin{Bsmallmatrix}a&b\\c&d\end{Bsmallmatrix}\quad
 \begin{vsmallmatrix}a&b\\c&d\end{vsmallmatrix}\quad
 \begin{Vsmallmatrix}a&b\\c&d\end{Vsmallmatrix}
\]
The remaining text follows the displays.

For each index we have
\[
 \begin{aligned}
  S_i(x) &= \int_X (x_i+y_i)\,d\mu_X\\
   &= \int_A x_i\,d\mu_A\\
   &= T_i(x).
 \end{aligned}
\]
Thus the endpoints agree.
\[
 \begin{aligned}
  x &= a + b\\
  y &= x - b\\
    &+ c
 \end{aligned}
\]
The next text begins here.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::{*, inline, binom, dot, tfrac}
amsart(size=11, manuscript::get())

...

For a pair of compact rows,

$$
    F(p) = cases(
        fixed((sum_(i=1)^n sigma_i^(2 p slash (2-p))))^(-(2-p)slash p) "," & 1 <= p<2 "," ,
        fixed((limits("max")_(1 <= i <= n) sigma_i^2))^(-1) "," & 2 <= p <= infinity.
    )
$$

A matrix uses the same strut.

$$ bmat(sum_(i=1)^n i,limits("max")_j x_j; 0,x) $$

The style can also be chosen explicitly.

$$ mat(display(sum_(i=1)^n i),x; 0,1) $$

Take $ smallmatrix(u,v; x,y) $ and $ op("sin") psmallmatrix(a,b; c,d)_x A $ as blocks.

$$ A_(smallmatrix(1,2; 3,4)) = smallmatrix(r,frac(u,v); w,z). $$

$$ R=lr((smallmatrix(op("cos") theta,-op("sin") theta; op("sin") theta,op("cos") theta))). $$

$$
    psmallmatrix(a,b; c,d) quad bsmallmatrix(a,b; c,d) quad Bsmallmatrix(a,b; c,d)
    quad vsmallmatrix(a,b; c,d) quad Vsmallmatrix(a,b; c,d)
$$

The remaining text follows the displays.

For each index we have

$$
    aligned(
        S_i(x) & = integral_X (x_i+y_i) thin d mu_X;
        & = integral_A x_i thin d mu_A;
        & = T_i(x).
    )
$$

Thus the endpoints agree.

$$
    aligned(
        x & = a + b;
        y & = x - b;
        & + c
    )
$$

The next text begins here.
"""
    for size in (10, 11, 12):
        source = tex.replace("11pt", f"{size}pt")
        draft = yu.replace("size=11", f"size={size}")
        returned, _, _ = roundtrip_positions(root, yulang, source, draft, 315)
        for env in ("cases", "bmatrix", "pmatrix", "smallmatrix", "aligned", "psmallmatrix",
                    "bsmallmatrix", "Bsmallmatrix", "vsmallmatrix", "Vsmallmatrix"):
            if r"\begin{" + env + "}" not in returned:
                raise ValueError(("expected environment", env))
        if not re.search(r"\\left\(\s*\\begin\{smallmatrix\}", returned):
            raise ValueError("explicit left/right lost on smallmatrix")
    print("AMS array cell styles, extensible fences and aligned rows at 10/11/12pt OK")


def check_inline_fences(root, yulang):
    # An ordinary vertical bar does not turn a binary dot into an
    # isolated symbol. A named pair still acts as opening/closing marks.
    tex = r"""\documentclass[11pt]{amsart}
\usepackage{mathtools}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
We now fix the notation for this family. For $K>0$ and $h\geq0$, set
$\mathcal C(K,h)=\{\mathcal P\mid\mathcal P:\operatorname{Range}(K,+\infty;h)\}$. For $n\geq1$ we continue with this notation.
Let $L=(\int |G|^2\,d\pi)^{1/2}$ in the next line. The operator and its argument are separate.
An example uses $N=\|\cdot\|_p$ inside text.
Then $\|\cdot\|_p$ stands alone and $M=|\cdot|$ also fits.
\[
 \|\cdot\|_2,\quad N=\|\cdot\|_p,\quad M=|\cdot|.
\]
The following line uses a different convention.
\[
 \lVert\cdot\rVert_2,\quad N=\lVert\cdot\rVert_p,\quad M=\lvert\cdot\rvert.
\]
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::{*, inline, binom, dot, tfrac}
my Range = '$op("Range")$
amsart(size=11, manuscript::get())

...

We now fix the notation for this family. For $ K>0 $ and $ h>=0 $, set $ cal(C)(K,h)=fixed(brace.l cal(P)mid cal(P):\Range;(K,+infinity;h) brace.r) $. For $ n>=1 $ we continue with this notation. Let $ L=fixed((integral|G|^2 thin d pi))^(1 slash 2) $ in the next line. The operator and its argument are separate. An example uses $ N=|| dot ||_p $ inside text. Then $ || dot ||_p $ stands alone and $ M=| dot | $ also fits.

$$ || dot ||_2,quad N=|| dot ||_p,quad M=| dot |. $$

The following line uses a different convention.

$$ fixed(|| dot ||)_2,quad N=fixed(|| dot ||)_p,quad M=abs(dot). $$
"""
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 240)
    for pattern in (r"\Vert \cdot \Vert", r"\lVert\cdot\rVert", r"(\int", r": \operatorname{Range}"):
        if pattern not in returned:
            raise ValueError(("expected inline math", pattern))
    print("AMS set relation, fixed integral and ordinary versus paired bars OK")


def check_nested_spacing(root, yulang):
    # The two medium spaces around a binary operator are still elastic
    # when its parentheses are inside the argument of another function.
    text = (r"We use the family $N((n-1)t,2t)$ in this argument. "
            r"The second coordinate determines the scale and the first coordinate "
            r"depends on the dimension. Next take $F[x+(y-1)]$ and compare it "
            r"with $G((x+y)z,t)$ for every positive real number in this interval.")
    tex = r"""\documentclass{amsart}
\usepackage{microtype}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
""" + text + "\n\\end{document}"
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(microtype=true, manuscript::get())

...

""" + text + "\n"
    roundtrip_positions(root, yulang, tex, yu, 150)


def check_final_protrusion(root, yulang):
    # The period can protrude when the line is packed. While choosing
    # the breaks, pdfTeX sees parfillskip as the last item instead.
    text = ("A proof of this estimate needs only the definition of the norm and "
            "the triangle inequality. Another application of this result gives "
            "the required formula of the family.")
    tex = r"""\documentclass{amsart}
\usepackage[T1]{fontenc}
\usepackage{lmodern,microtype}
\usepackage[hidelinks]{hyperref}
\begin{document}
""" + text + "\n\\end{document}"
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(lmodern=true, microtype=true, manuscript::get())

...

""" + text + "\n"
    _, ref, _ = roundtrip_positions(root, yulang, tex, yu, 115)
    assert any(line["key"] == "family" for line in ref[0]["lines"]), ref


def check_script_expansion(root, yulang, size=11, lmodern=False):
    # The letter and digit are on the main list. The scripts are boxes.
    # At 11 pt excluding both nuclei changes a break in the first paragraph.
    tex = TEX[:TEX.index(r"\title")].replace("10pt", f"{size}pt")
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::*
amsart(size=SIZE, microtype=true, manuscript::get())

...

""".replace("SIZE", str(size))
    if lmodern:
        tex += "\\usepackage[T1]{fontenc}\\usepackage{lmodern}\n"
        yu = yu.replace("amsart(", "amsart(lmodern=true, ")
    tex += "\\usepackage{microtype}\n\\begin{document}\n"
    content = (
        "The leading coefficient $2^n$ and the sum $3_k+4^m$ appear in the first estimate. "
        r"The same bound applies to $2^{-1/2}\Gamma^{\infty}$ and to $2^m\Gamma^n$. "
        "We obtain the result from this identity by taking a limit.\n\n"
        "For each $n$ write $A_n=2^n$ and $B_n=3^n$. If $n$ is positive, the difference "
        "between these two expressions is given by $3^n-2^n$. We use the previous estimate "
        "again to give a lower bound.\n\n"
        "An index $2_i^k$ or $3^{a+b}$ may appear at the next endpoint. Compare the terms "
        "$2^n$ and $3^n$ in the same expression. The calculation requires no further estimates."
    )
    tex += content + "\n\\end{document}\n"
    content = content.replace(r"2^{-1/2}\Gamma^{\infty}", "2^(-1 slash 2) Gamma^infinity")
    content = content.replace(r"\Gamma", " Gamma").replace("{a+b}", "(a+b)")
    yu += re.sub(r"\$([^$]+)\$", r"$ \1 $", content) + "\n"
    roundtrip_positions(root, yulang, tex, yu, 390)


def check_extension_ink(root, double):
    # Each CMEX10 extension piece is .6 em tall. Sample the middle
    # of each piece separately, including both stems of a norm. Counting
    # coverage rather than black pixels includes antialiased stroke edges.
    xml = run(root, "mutool", "draw", "-q", "-F", "trace", "-o", "-", "ref.pdf", "1")
    glyph = "vextenddouble" if double else "vextendsingle"
    lines = []
    scale = 8
    for text in ET.fromstring(xml).iter("fill_text"):
        a, b, c, d, e, f = map(float, text.get("transform").split())
        for span in text.iter("span"):
            em = float(span.get("trm").split()[0])
            for g in span.findall("g"):
                if g.get("glyph") != glyph:
                    continue
                x, y = float(g.get("x")), float(g.get("y")) - .3 * em
                for shift in ([.1665, .3885] if double else [.1665]):
                    u = x + shift * em
                    lines.append((scale * (a*u + c*y + e), scale * (b*u + d*y + f)))
    if len(lines) < 8:
        raise ValueError((glyph, lines))

    def strokes(name):
        gray = run(root, "mutool", "draw", "-q", "-r", str(72*scale), "-F", "pgm", "-o", "-", name, "1")
        header = re.match(rb"P5\s+(\d+)\s+(\d+)\s+255\s", gray)
        if not header:
            raise ValueError("expected a grayscale PGM")
        width, height = map(int, header.groups())
        result = []
        for x, y in lines:
            start = header.end() + int(y)*width + round(x)
            values = [255-c for c in gray[start-scale:start+scale]]
            mass = sum(values)
            if not mass:
                raise ValueError((name, x, y, "missing stem"))
            center = sum((i+.5-scale)*v for i,v in enumerate(values))/(scale*mass)
            # The ends of a CMEX stack protrude past its box. Scan in a
            # one-bp strip to catch both shortened caps and gaps at joins.
            def ink(row):
                pos = header.end() + row*width + round(x) - scale//2
                return min(gray[pos:pos+scale]) < 128

            top = bottom = int(y)
            while top > 0 and ink(top-1):
                top -= 1
            while bottom+1 < height and ink(bottom+1):
                bottom += 1
            result.append((mass/(255*scale), center, top, bottom))
        return result

    for (w,x,t,b), (v,u,p,q) in zip(strokes("ref.pdf"), strokes("article.pdf")):
        if abs(w-v) > .07 or abs(x-u) > .13:
            raise ValueError((glyph, w, v, x, u))
        # Each end is quantized to one pixel at 576 dpi.
        if max(abs(t-p), abs(b-q), abs((b-t)-(q-p))) > 2:
            raise ValueError((glyph, "vertical extent", t, b, p, q))


def check_align_columns(root, yulang, size=11):
    # amsmath divides leftover width between both margins and the
    # inter-pair gaps. Missing final pairs still reserve their columns.
    tex = TEX[:TEX.index(r"\title")].replace("10pt", f"{size}pt")
    tex += r"""\begin{document}
Consider two independent equations.
\begin{align*}
x &= a+b, & y &= c+d,\\
p+q &= r, & s+t &= u+v+w.
\end{align*}
The third pair is absent on the last line.
\begin{align}
A &= B, & C &= D, & E &= F, \label{first}\\
x+y &= z, & u &= v. \label{second}
\end{align}
The axes are shared by both rows.
\begin{align}
x &= LHS, & y &= RHS, \label{tight}\\
u &= w, & z &= v. \label{short}
\end{align}
Here the number needs part of the margin.
\begin{align*}
x &= WIDE, & y &= RHS, \\
u &= w, & z &= v.
\end{align*}
The separation still has a lower bound.
\begin{align}
x &= WIDE, & y &= RHS, \label{wide}\\
u &= w, & z &= v. \label{last}
\end{align}
A long row can displace the number.

The next two pairs stay together.
\[
 \begin{aligned}
  P(x)&=x^2&&\text{for }x>0\\
  Q(x)&=-x&&\text{for }x<0
 \end{aligned}
\]
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::{*, align}
amsart(size=SIZE, manuscript::get())

...

Consider two independent equations.

$$
    x & =a+b, & y & =c+d, \
    p+q & =r, & s+t & =u+v+w.
$$

The third pair is absent on the last line.

\align:
    $$:first
        A & =B, & C & =D, & E & =F,
    $$
    $$:second
        x+y & =z, & u & =v.
    $$

The axes are shared by both rows.

\align:
    $$:tight
        x & =LHS, & y & =RHS,
    $$
    $$:short
        u & =w, & z & =v.
    $$

Here the number needs part of the margin.

$$
    x & =WIDE, & y & =RHS, \
    u & =w, & z & =v.
$$

The separation still has a lower bound.

\align:
    $$:wide
        x & =WIDE, & y & =RHS,
    $$
    $$:last
        u & =w, & z & =v.
    $$

A long row can displace the number.

The next two pairs stay together.

$$:
    P(x) &=x^2 & &"for "x>0 \
    Q(x) &=-x & &"for "x<0
$$
""".replace("SIZE", str(size))
    if size == 12:
        tex = tex.replace("12pt]", "12pt,reqno]")
        yu = yu.replace("amsart(", 'amsart(tags="right", ')
    # Approach the tag, then leave less than 3 * \minalignsep free.
    count, wide = {10: (16, 19), 11: (14, 17), 12: (13, 16)}[size]
    for key, n in (("LHS", count // 2), ("RHS", count - count // 2),
                   ("WIDE", wide - (count - count // 2))):
        value = "+".join(["1"] * n)
        tex = tex.replace(key, value)
        yu = yu.replace(key, value)
    source, _, _ = roundtrip_positions(root, yulang, tex, yu, 300)
    for env in (r"\begin{align*}", r"\begin{align}", r"\begin{aligned}"):
        if env not in source:
            raise ValueError(f"missing {env}")


def check_middle_bars(root, yulang, size=11):
    # Neither side of \middle has the automatic spacing of \mid.
    # The tallest operand sets the required size even across two bars.
    tex = TEX[:TEX.index(r"\title")].replace("10pt", f"{size}pt")
    tex += r"""\begin{document}
Compare $a\left\{x\middle|P(x)\right\}b$ and $x\mid P(x)$.
\[a\left\{x\middle|P(x)\right\}_i b + x\Bigm|P(x)\]
A tall operand can precede the first separator.
\[\left(\frac{x}{y}\middle|+z\middle|t\right)\]
The last operand can also be the tallest.
\[\left\{B(x)\ \middle|\ \begin{array}{l}x>0\\ y>0\\ z>0\end{array}\right\}\]
The two groups have independent heights.
\[\left\langle x\middle|\left\{y\middle|\frac{1}{y}\right\}\right\rangle\]
This identity completes the comparison.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::*
amsart(size=SIZE, manuscript::get())

...

Compare $ a lr(brace.l x middle(bar) P(x) brace.r)b $ and $ x mid P(x) $.

$$ a lr(brace.l x middle(bar) P(x) brace.r)_i b+x Big(mid) P(x) $$

A tall operand can precede the first separator.

$$ lr((frac(x,y) middle(bar) +z middle(bar) t)) $$

The last operand can also be the tallest.

$$ lr(brace.l B(x)" " middle(bar) " " array("l"; x>0; y>0; z>0) brace.r) $$

The two groups have independent heights.

$$ lr(⟨x middle(bar) lr(brace.l y middle(bar) frac(1,y) brace.r)⟩) $$

This identity completes the comparison.
""".replace("SIZE", str(size))
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 160)
    assert returned.count(r"\middle|") == 7
    assert r"\mid " in returned and r"\Bigm|" in returned
    assert r"\right\}_{i}" in returned
    check_extension_ink(root, False)


def check_scalable_norms(root, yulang, size=11):
    tex = TEX[:TEX.index(r"\title")].replace("10pt", f"{size}pt")
    tex += r"""\begin{document}
Test $a\left\|x\right\|b$ and $a\lVert x\rVert b$ between two variables.
\[(a)\left\|x\right\|_p(b)+\left\|a\right\|\lVert b\rVert\left\|c\right\|\]
Pairs next to a scalable norm keep their thin spaces.
\[a\left\|x\right\|b+a\left\|x\right\|_p b+a\left\|x\right\|_q b\]
These norms are defined by the author.
\[\left\|(I-H_{n,d})A\right\|_{(d)}\leq \lVert T\rVert_{(p)}\]
The index belongs to the box on the left.
\[\left\|\frac{x}{y}\right\|_p+\lVert\frac{x}{y}\rVert_p\]
The last pair has a fixed height.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::*
my norm arg = '$lr(|| \arg; ||)$
my indexed arg = '$lr(|| \arg; ||)_q$
amsart(size=SIZE, manuscript::get())

...

Test $ a lr(|| x ||)b $ and $ a fixed(|| x ||)b $ between two variables.

$$ (a)lr(|| x ||)_p (b)+lr(|| a ||)fixed(|| b ||)lr(|| c ||) $$

Pairs next to a scalable norm keep their thin spaces.

$$ a norm(x)b+a norm(x)_p b+a indexed(x)b $$

These norms are defined by the author.

$$ lr(|| (I-H_(n,d))A ||)_((d)) <= fixed(|| T ||)_((p)) $$

The index belongs to the box on the left.

$$ lr(|| frac(x,y) ||)_p+fixed(|| frac(x,y) ||)_p $$

The last pair has a fixed height.
""".replace("SIZE", str(size))
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 185)
    assert returned.count(r"\left\|") == returned.count(r"\right\|") == 9
    assert returned.count(r"\lVert") == returned.count(r"\rVert") == 4
    assert r"\right\|_{(d)}" in returned
    check_extension_ink(root, True)
    text = run(root, "mutool", "draw", "-q", "-F", "txt", "-o", "-", "article.pdf", "1").decode()
    if text.count("‖") != 26:
        raise ValueError(("a norm must copy as two double bars", text))


def check_ams_ties(root, yulang):
    # In amsart a tie consumes adjacent interword glue, even at a
    # source line boundary. Keep the link after it on the same line.
    address = "https://example.org/part"
    text = """See Part~ 2, Part ~3, Part ~~ 4 and Section~ $ X $.

The computation for the larger interval follows from the estimate of Section~ LINK in the next chapter.

Use the same bounds in the remainder of the proof."""
    original = text.replace("~ LINK", "~\n" + r"\href{" + address + "}{13.4}")
    draft = text.replace("~", "\u00a0").replace("LINK", r'\link("' + address + '")[13.4]')
    tex = r"""\documentclass{amsart}
\usepackage[hidelinks]{hyperref}
\begin{document}
""" + original + "\n\\end{document}"
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(manuscript::get())

...

""" + draft + "\n"
    returned, ref, _ = roundtrip_positions(root, yulang, tex, yu, 138)
    assert any("section134" in row["key"] for row in ref[0]["lines"])
    assert r"\href{" + address + "}{13.4}" in returned


def check_display_word_space(root, yulang):
    # A closing brace stops \ignorespaces after the display. A bare
    # \space{} at that point would be expanded and discarded as well.
    tex = r"""\documentclass{amsart}
\usepackage[hidelinks]{hyperref}
\begin{document}
First {\[x=y\]}
Next statement.

Second \[y=z\]{\space}{\space}Two spaces.

Third \[z=x\]No extra space.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::*
use std::mark::print::*
amsart(manuscript::get())

...

First

$$ x=y $$

\space;Next statement.

Second

$$ y=z $$

\space;\space;Two spaces.

Third

$$ z=x $$

No extra space.
"""
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 45)
    assert r"{\space}Next statement." in returned
    assert r"{\space}{\space}Two spaces." in returned


def optical_article():
    tex = TEX[:TEX.index(r"\title")].replace("10pt", "11pt")
    tex += r"""\usepackage[T1]{fontenc}
\usepackage{lmodern,microtype}
\usepackage[hidelinks]{hyperref}
\begin{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::*
use std::mark::print::*
amsart(size=11, lmodern=true, microtype=true, manuscript::get())

...

"""
    return tex, yu


def check_compound_slashes(root, yulang):
    tex, yu = optical_article()
    # Neither slash adds a legal break to a TeX word.
    text = ("For each closed interval the following construction gives a test of "
            "right/left continuity at both endpoints of the interval.\n\n"
            "The resulting bound holds for each compact metric space with the "
            "weak/strong convergence hypotheses given above.\n")
    tex += text
    yu += text
    roundtrip_positions(root, yulang, tex + "\\end{document}\n", yu, 176)


def check_abstract_measure(root, yulang):
    # TeX measures a 30pc page less two 3pc margins. Rounding those
    # separately changes the second line from badness 12 to 13 and
    # charges \adjdemerits for the transition from loose to tight.
    summary = ("Here we study a group of simple lines on a disk and show that "
               "the length of three arrows inside our bounded circle can generally be measured "
               "using only the positions of their endpoints.")
    tex = TEX.replace("We describe a map between two intervals.", summary)
    yu = YUMARK.replace("We describe a map between two intervals.", summary)
    yu = yu.replace("std::mark::ams::*", "std::mark::ams::article::*").replace(
        "write_article manuscript::get()", "amsart(size=10, manuscript::get())")
    text = "We start with a short observation about the chosen lines."
    roundtrip_positions(root, yulang, tex + text + "\\end{document}\n", yu + text, 165)


def check_local_emergency_stretch(root, yulang):
    # Only the emergency pass can break before the first number. Repeat
    # the same text to catch leakage from both the inner and outer groups.
    text = ("The two groups have orders given in the table above by just "
            "the integers 1234567890 and 314159.")
    tex = TEX[:TEX.index(r"\title")] + rf"""\begin{{document}}
{{\emergencystretch=1.5em
{text}

{{\emergencystretch=0em
{text}\par}}
{text}\par}}
{text}
\end{{document}}
"""
    yu = rf"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(overfull="tex", manuscript::get())

...

\emergency_stretch(1.5):
    {text}

    \emergency_stretch(0):
        {text}

    {text}

{text}
"""
    _, ref, _ = roundtrip_positions(root, yulang, tex, yu, 312)
    ends = [line["key"].endswith("integers") for line in ref[0]["lines"][:8:2]]
    if ends != [True, False, True, False]:
        raise ValueError(("expected alternating emergency breaks", ends))


def check_textup_correction(root, yulang):
    # CMR10 has a nonzero correction for upright f. LaTeX's \sw@slant
    # removes the interword skip, inserts the kern and restores the skip.
    tex = TEX[:TEX.index(r"\title")] + r"""\begin{document}
The proof of \textup{(i)} applies to the first statement.

The proof of (i) applies to the first statement.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(size=10, manuscript::get())

...

The proof of \textup[(i)] applies to the first statement.

The proof of (i) applies to the first statement.
"""
    roundtrip_positions(root, yulang, tex, yu, 67)


def check_theorem_number(root, yulang):
    # T1 lmbx10 has a correction after "a" even in upright type.
    # A number written inside a starred heading is ordinary text.
    tex = TEX[:TEX.index(r"\title")].replace("10pt", "11pt")
    tex += r"""\usepackage[T1]{fontenc}
\usepackage{lmodern}
\newtheorem{lemma}{Lemma}
\newtheorem*{plain}{Lemma 1}
\begin{document}
\begin{lemma}Every element has a unique minimal representative.\end{lemma}
\begin{plain}Every element has a unique minimal representative.\end{plain}
\begin{lemma}The converse follows from the previous statement.\end{lemma}
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
my lemma = newtheorem("Lemma", "lemma", "document")
my plain = newtheorem("Lemma 1", "plain", "unnumbered")
amsart(size=11, lmodern=true, manuscript::get())

...

\lemma:
    Every element has a unique minimal representative.

\plain:
    Every element has a unique minimal representative.

\lemma:
    The converse follows from the previous statement.
"""
    roundtrip_positions(root, yulang, tex, yu, 123)


def check_reference_expansion(root, yulang):
    tex, yu = optical_article()
    lead = "First fix the following equality.\n"
    tex += lead
    yu += lead + "\n"
    # A tag box keeps its width. At 11 pt allowing the numbers to
    # shrink puts 'at' on the preceding line in the second example.
    tex += r"\begin{equation}x=y\tag{5.1}\label{bound}\end{equation}" + "\n"
    yu += r'$$ x=y \tag("5.1") \label("bound") $$' + "\n\n"
    for word in ("lower", "independent"):
        text = (f"We apply the upper bound in LABEL and the {word} bound in LABEL "
                "at each point of the interval. This proves the assertion.\n\n")
        tex += text.replace("LABEL", r"\eqref{bound}")
        yu += text.replace("LABEL", r"\paren_ref:bound;")
    returned, _, _ = roundtrip_positions(root, yulang, tex + "\\end{document}\n", yu, 142)
    assert returned.count(r"\eqref{") == 4


def check_citation_expansion(root, yulang, *, database=False):
    # \@cite@ofmt packs only the mark. The brackets and locator are
    # ordinary upright prose, including in an italic theorem.
    tex, yu = optical_article()
    tex = tex.replace(r"\begin{document}", r"""\newtheorem{lemma}{Lemma}
\begin{document}""")
    yu = yu.replace("amsart(", 'my lemma = newtheorem("Lemma", "lemma", "document")\namsart(')
    tex += r"""Apply \cite[Theorem 2.8]{one} simultaneously to these countably many kernel sequences and to the polynomial expressions.
\begin{lemma}
The representation of \cite[Proposition 2.5 and Theorems 2.7 and 2.8]{one} can be chosen so that every element has a bounded representative.
\end{lemma}
The estimate in \cite{one} also applies to each of the restrictions of these maps to smaller intervals.
\begin{thebibliography}{9}
\bibitem{one} A. Young, A first example.
\end{thebibliography}
\end{document}
"""
    yu += r"""Apply \citations[\bibref("one"), Theorem 2.8] simultaneously to these countably many kernel sequences and to the polynomial expressions.

\lemma:
    The representation of \citations[\bibref("one"), Proposition 2.5 and Theorems 2.7 and 2.8] can be chosen so that every element has a bounded representative.

The estimate in \citation("one") also applies to each of the restrictions of these maps to smaller intervals.

\reference_list(widest="9", "References"):
    \bibitem("one", "1")A. Young, A first example.
"""
    if database:
        (root / "refs.bib").write_text("@misc{one, title={The first book}}\n")
        tex = tex[:tex.index(r"\begin{thebibliography}")] + r"""\bibliographystyle{amsplain}
\begin{thebibliography}{1}
\bibitem{one} \textit{The first book}.
\end{thebibliography}
\end{document}
"""
        yu = "use std::mark::bibliography::*\n" + yu[:yu.index(r"\reference_list")]
        yu = yu.replace(r'\citation("one")', r'\bib("one")')
        yu = re.sub(r'\\citations\[\\bibref\("one"\), (.+?)\]', r'\\bib_at("one", "\1")', yu)
        yu += r'\bibtex("amsplain", "refs.bib")' + "\n"
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 267)
    if returned.count(r"\cite") != 3:
        raise ValueError(returned)
    for name in ("ref.pdf", "article.pdf", "returned.pdf"):
        xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name)
        glyphs = [(g.get("c"), font.get("name"), float(font.get("size")))
                  for font in ET.fromstring(xml).iter("font") for g in font.iter("char")]
        citations = [(a, b) for a, b in zip(glyphs, glyphs[1:]) if a[0] == "[" and b[0] == "1"]
        if len(citations) < 3 or len({round(a[2], 2) for a, _ in citations[:3]}) < 2:
            raise ValueError((name, citations))
        for bracket, mark in citations[:3]:
            if ("Italic" in bracket[1] or "Italic" in mark[1]
                    or abs(mark[2] - 10.95 * 72 / 72.27) > .01):
                raise ValueError((name, bracket, mark))


def check_database_expansion(root, yulang):
    check_citation_expansion(root, yulang, database=True)


def check_manual_amsplain(root, yulang):
    # A two-digit reserve must right-align the one-digit marks. A change
    # in \@biblabel must not change the brackets or the links of \cite.
    tex, yu = optical_article()
    tex += r"""Compare \cite{one} with \cite{two}.
\bibliographystyle{amsplain}
\begin{thebibliography}{99}
\bibitem{one} A. Young, The first book.
\bibitem{two} B. Young, The second book.
\end{thebibliography}
\end{document}
"""
    yu += r"""Compare \citation("one") with \citation("two").

\reference_list(style="amsplain", widest="99", "References"):
    \bibitem("one", "1")A. Young, The first book.

    \bibitem("two", "2")B. Young, The second book.
"""
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 63)
    if (returned.count(r"\bibliographystyle{amsplain}") != 1
            or r"\begin{thebibliography}{99}" not in returned
            or returned.count(r"\cite{") != 2 or returned.count(r"\bibitem{") != 2):
        raise ValueError(returned)


def check_proof_labels(root, yulang):
    # amsart uses an item label. Its interword glue and italic glyphs
    # keep their natural widths even on an expanded or compressed line.
    tex, yu = optical_article()
    yu = "use std::mark::ams::theorem::*\n" + yu
    body = ("Consider the restriction of the map to the compact interval. "
            "The image of every closed subinterval is closed and bounded.")
    for heading in ("", "Proof of the first assertion", "Proof of the converse"):
        optional = f"[{heading}]" if heading else ""
        prefix = r"\proof_heading[" + heading + ".]" if heading else ""
        tex += "\\begin{proof}" + optional + "\n" + body + "\n\\end{proof}\n"
        yu += "\\proof:\n    " + prefix + body + "\n\n"
    tex += r"\begin{proof}[\textup{Second proof?}]" + body + "\n\\end{proof}\n"
    yu += r'\proof(title="Second proof?", upright=true):' + "\n    " + body + "\n"
    returned, _, _ = roundtrip_positions(root, yulang, tex + "\\end{document}\n", yu, 423)
    assert returned.count(r"\begin{proof}") == 4


def check_operator_expansion(root, yulang):
    tex, yu = optical_article()
    # Keep operator names packed while expanding the digits and
    # parentheses on either side of them.
    text = ("Consider both EXPR1 and EXPR2. The simple triangle inequality provides "
            "an immediate upper bound on the total length of these paths.\n")
    tex += text.replace("EXPR1", r"$2\operatorname{dist}(A,B)$").replace(
        "EXPR2", r"$3\operatorname{dist}(B,C)$")
    yu += text.replace("EXPR1", '$ 2 op("dist")(A,B) $').replace(
        "EXPR2", '$ 3 op("dist")(B,C) $')
    returned, _, _ = roundtrip_positions(root, yulang, tex + "\\end{document}\n", yu, 105)
    assert returned.count(r"\operatorname{dist}") == 2


def check_nested_operator_fences(root, yulang, size=11):
    # A named limit such as min without a script has ordinary height.
    # A sum or a named operator with a limit above or below the nucleus
    # can stretch the whole pair, changing the following baseline.
    tex = TEX[:TEX.index(r"\title")].replace("10pt", f"{size}pt")
    tex += r"""\begin{document}
Define the truncated function by
\[T(t)=\max\{-R,\min\{R,t\}\},\qquad S(t)=T(t)+1.\]
Next compare the minimum and the truncated minimum.
\[x(\min\{a,b\})y + \left(\sum_{i=1}^n b_i\right)c.\]
These formulas also hold at the two endpoints.
\[D(E,F)=\max\left\{\sup_{x\in E}\inf_{y\in F}d(x,y),\sup_{y\in F}\inf_{x\in E}d(x,y)\right\}.\]
The distance is symmetric.
\[\left(\sup^{n} u\right)V + W\left[\inf_{x}^{y}v\right]Z.\]
Compare short and tall powers.
\[s\left[x\right]^2+s[x]^2+s^a\left[\frac{x}{y}\right]^b.\]
Finally compare the two bounds.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::*
amsart(size=SIZE, manuscript::get())

...

Define the truncated function by

$$ T(t)=limits("max")fixed(brace.l -R,limits("min")fixed(brace.l R,t brace.r) brace.r),wide S(t)=T(t)+1. $$

Next compare the minimum and the truncated minimum.

$$ x(limits("min")fixed(brace.l a,b brace.r))y + (sum_(i=1)^n b_i)c. $$

These formulas also hold at the two endpoints.

$$ D(E,F)=limits("max")lr(brace.l limits("sup")_(x in E)limits("inf")_(y in F)d(x,y),limits("sup")_(y in F)limits("inf")_(x in E)d(x,y) brace.r). $$

The distance is symmetric.

$$ lr((limits("sup")^n u))V + W lr([limits("inf")_x^y v])Z. $$

Compare short and tall powers.

$$ s lr([x])^2+s[x]^2+s^a lr([frac(x,y)])^b. $$

Finally compare the two bounds.
""".replace("SIZE", str(size))
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 220)
    assert r"\max \{" in returned and r"\left(" in returned
    assert r"\max \left\{ \sup_{" in returned and r"\left[ \inf_" in returned
    assert r"\left[ x \right]^{2}" in returned
    assert r"{\left[" not in returned


def check_ligature_breaks(root, yulang):
    # An unbroken word keeps its original ligatures. Near the right
    # margin the same ff/ffi can become f- followed by f or fi.
    text = """The differences remain difficult to explain in an efficient way. The second coefficient is fixed.

Our assumptions hold on every closed subset of the space which admits all differences below the common upper bound in our example.

Our assumptions hold on every closed subset of the space which admits all difficult choices of the lower bound for this interval.

The differences between these coefficients are clearly visible in the figure."""
    # Glyph indices for color and link boundaries straddle both a
    # selected cut and several ligatures retained on their original line.
    target = "difficult choices"
    address = "https://example.org/choice"
    original = text.replace(target, r"\textcolor{red}{\href{" + address + "}{" + target + "}}")
    draft = text.replace(target, r'\textcolor(255,0,0)[\link("' + address + '")[' + target + ']]')
    tex = r"""\documentclass{amsart}
\usepackage{xcolor}
\usepackage[hidelinks]{hyperref}
\begin{document}
""" + original + "\n\\end{document}"
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(manuscript::get())

...

""" + draft + "\n"
    returned, ref, _ = roundtrip_positions(root, yulang, tex, yu, 330)
    assert r"\href{" + address + "}{" + target + "}" in returned
    lines = [row["key"] for row in ref[0]["lines"]]
    for end, start in [("coef", "ficient"), ("dif", "ferences"), ("dif", "ficult")]:
        assert any(a.endswith(end) and b.startswith(start) for a, b in zip(lines, lines[1:])), lines
    for pdf in ("article.pdf", "returned.pdf"):
        links = run(root, "mutool", "show", pdf, "pages/1/Annots/*/A/URI")
        assert links.count(address.encode()) == 2, links


def check_runin_counter(root, yulang):
    # A counter adjustment leaves amsart's run-in heading pending.
    # The first word can therefore select a smaller design for both
    # the heading and its two en spaces. The next heading is ordinary.
    tex = r"""\documentclass{amsart}
\usepackage{xcolor}
\begin{document}
\section{Discussion}
A preliminary observation.
\subsection{\textcolor{red}{Profile compactness}}
\addtocounter{subsection}{-1}
{\scriptsize\textcolor{red}{The bound holds for every vector and all radial parameters.}}
\subsection{Proof of the estimate}
\setcounter{subsection}{3}
This subsection follows the original counter.
\subsection{Further estimates}
This subsection follows the assigned counter.
\end{document}"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(manuscript::get())

...

# Discussion

A preliminary observation.

\subsection_title(numbered=true)[\textcolor(255,0,0)[Profile compactness]]

\add_counter("subsection", -1)

\textcolor(255,0,0)[\scriptsize[The bound holds for every vector and all radial parameters.]]

\subsection_title(numbered=true)[Proof of the estimate]

\set_counter("subsection", 3)

This subsection follows the original counter.

\subsection_title(numbered=true)[Further estimates]

This subsection follows the assigned counter.
"""
    roundtrip_positions(root, yulang, tex, yu, 210)


def check_heading_list(root, yulang):
    # amsthm defers a theorem heading when the first paragraph starts
    # with a list. Check both textup and inherited italic markers.
    tex = r"""\documentclass[10pt]{amsart}
\usepackage{enumitem}
\newtheorem{result}{Result}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
We record two properties.
\begin{result}\label{first}
\begin{enumerate}[label=\textup{(\alph*)},leftmargin=2em,topsep=0.4em,itemsep=0.25em]
\item Each of the two bounds is attained by some continuous function on the same compact interval.
\item Both estimates hold for the same function.
\end{enumerate}
\end{result}
This proves the assertion of Result~\ref{first}.
\begin{result}[Composition]
\begin{enumerate}
\item The sum of two solutions need not agree with the solution obtained by composing the maps.
\item Each function is bounded.
\end{enumerate}
\end{result}
The end of the list is followed by this paragraph.
\begin{result}
This ordinary introduction precedes the list.
\begin{enumerate}
\item The first item follows the introduction.
\item The second item follows the first.
\end{enumerate}
\end{result}
The final line is unchanged.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::*
use std::mark::ams::theorem::*
my result = newtheorem("Result", "result", "document")
amsart(size=10, manuscript::get())

...

We record two properties.

\result(ref="first"):
    \enumerate(label="(a)", spacing=0.25, margin=2, around=0.4):
        1. Each of the two bounds is attained by some continuous function on the same compact interval.

        2. Both estimates hold for the same function.

This proves the assertion of \ref:first;.

\result:
    \theorem_note[Composition]

    \enumerate:
        1. The sum of two solutions need not agree with the solution obtained by composing the maps.

        2. Each function is bounded.

The end of the list is followed by this paragraph.

\result:
    This ordinary introduction precedes the list.

    \enumerate:
        1. The first item follows the introduction.

        2. The second item follows the first.

The final line is unchanged.
"""
    for size in (10, 11, 12):
        source = tex.replace("[10pt]", f"[{size}pt]")
        draft = yu.replace("size=10", f"size={size}")
        returned, _, _ = roundtrip_positions(root, yulang, source, draft, 450)
        if returned.count(r"\begin{enumerate}") != 3 or r"\label{first}" not in returned:
            raise ValueError(returned)


def check_lower_arrows(root, yulang):
    # An empty upper label does not turn a variable arrow into a fixed one.
    tex = r"""\documentclass[11pt]{amsart}
\usepackage{mathtools}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
For a positive integer $n$, the two statements $A_n\xrightarrow[n\to\infty]{} A$ and $A_n\xrightarrow[n\to\infty]{\triangle}A$ need not be equivalent.
\[
X \xrightarrow[i]{} Y \xleftarrow[n\to\infty]{} Z,\qquad U \xrightarrow[f]{g} V \xleftarrow{h} W.
\]
The lower limit also belongs to the arrow when it begins a cell.
\begin{align*}
A_n &\xrightarrow[n\to\infty]{} A,\\
B_n &\xleftarrow[n\to\infty]{} B.
\end{align*}
The final line is unchanged.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(size=11, manuscript::get())

...

For a positive integer $ n $, the two statements $ A_n xrightarrow("",n → ∞) A $ and $ A_n xrightarrow(△,n → ∞) A $ need not be equivalent.

$$ X xrightarrow("",i) Y xleftarrow("",n → ∞) Z,wide U xrightarrow(g,f) V xleftarrow(h) W. $$

The lower limit also belongs to the arrow when it begins a cell.

$$
    A_n & xrightarrow("",n → ∞) A, \
    B_n & xleftarrow("",n → ∞) B.
$$

The final line is unchanged.
"""
    returned, _, _ = roundtrip_positions(root, yulang, tex, yu, 155)
    if returned.count(r"\xrightarrow[") != 5 or r"\underset" in returned:
        raise ValueError(returned)


def check_list_displays(root, yulang):
    # amsart resets displayindent and displaywidth in everydisplay.
    # At the second equation this also changes the short-skip test.
    tex = r"""\documentclass[10pt]{amsart}
\usepackage{enumitem}
\newtheorem{result}{Result}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
Let us give two conditions.
\begin{enumerate}[leftmargin=3em]
  \item The first inequality is
  \[
    A+B=C.
  \]
  This also follows from the second assumption.
  \item The converse inequality is
  \[
    A=C-B.
  \]
\end{enumerate}

The two inequalities give equality.

\begin{result}
\begin{enumerate}[leftmargin=2em,label=\textup{(\alph*)}]
  \item The sum of two distances always satisfies
  \[
    d(x,y)+d(y,z)\ge d(x,z).
  \]
  \item Equality is possible on a line.
\end{enumerate}
\end{result}
The final paragraph is unchanged.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::*
use std::mark::ams::theorem::*
my result = newtheorem("Result", "result", "document")
amsart(size=10, manuscript::get())

...

Let us give two conditions.

\enumerate(margin=3):
    1. The first inequality is

    $$ A+B=C. $$

    This also follows from the second assumption.

    2. The converse inequality is

    $$ A=C-B. $$

The two inequalities give equality.

\result:
    \enumerate(label="(a)", margin=2):
        1. The sum of two distances always satisfies

        $$ d(x,y)+d(y,z) ≥ d(x,z). $$

        2. Equality is possible on a line.

The final paragraph is unchanged.
"""
    roundtrip_positions(root, yulang, tex, yu, 245)


def check_display_policy(root, yulang):
    # The first equation overflows by 2.15pt after shrinking both
    # medium spaces in each (x +/- b), including inside scripted pairs.
    tex = r"""\documentclass[11pt]{amsart}
\usepackage{mathtools}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
For fixed constants define
\[
G_{a,b}(x)\coloneqq a_+(x-b)_+^2-a_-(x+b)^2,\qquad
 a_+\coloneqq\max\{a,0\},\quad a_-\coloneqq\max\{-a,0\}.
\]
The endpoints are fixed throughout.
\[
 (A+B)^2,\qquad (A-B)^2,\qquad (A+B)_i^2,\qquad X^2.
\]
The following row has no script at its right edge.
\[
 (A+B),\qquad (A-B),\qquad (A+B),\qquad X.
\]
The final comparison is unchanged.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::ams::math::{*, inline, binom, dot, tfrac}
amsart(size=11, manuscript::get())

...

For fixed constants define

$$ G_(a,b)(x):=a_+(x-b)_+^2-a_-(x+b)^2,wide a_+:=limits("max")fixed(brace.l a,0 brace.r),quad a_-:=limits("max")fixed(brace.l -a,0 brace.r). $$

The endpoints are fixed throughout.

$$ (A+B)^2,wide (A-B)^2,wide (A+B)_i^2,wide X^2. $$

The following row has no script at its right edge.

$$ (A+B),wide (A-B),wide (A+B),wide X. $$

The final comparison is unchanged.
"""
    _, ref, trace = roundtrip_positions(root, yulang, tex, yu, 165)
    for options, keep in [('line_breaks="yumark"', True), ('display_breaks="yumark"', False),
                          ('layout="yumark", display_breaks="tex", hyphen_patterns="ams"', True)]:
        draft = yu.replace('size=11,', f'size=11, {options},')
        (root / "option.yu").write_text(draft)
        run(root, yulang, "option.yu", "-o", "option.pdf")
        rows = trace["pdf_rows"](root / "option.pdf")
        if keep:
            result = trace["compare"](ref, rows, .2)
            if result["first"]:
                raise ValueError((options, result))
        else:
            def endpoint(pages):
                return next(row["y"] for row in pages[0]["lines"] if row["key"].startswith("theendpoints"))
            if endpoint(rows) - endpoint(ref) < 10:
                raise ValueError(("missing display wrap", options))
    # At 10pt the first sum needs three rows at natural spacing.
    # It fits on two by reducing medmuskip on both. The second sum
    # still needs three even with no medium spaces left.
    sums = [" + ".join(["x"] * n) for n in (42, 56)]
    draft = yu.split("\n...\n", 1)[0].replace("size=11,", 'size=10, display_breaks="yumark",')
    draft += "\n...\n\n" + "\n\n".join("$$ " + s + " $$" for s in sums) + "\n"
    (root / "sums.yu").write_text(draft)
    run(root, yulang, "sums.yu", "-o", "sums.pdf")
    xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", "sums.pdf")
    lines = {}
    for font in ET.fromstring(xml).iter("font"):
        for ch in font.iter("char"):
            c = ch.get("c")
            if c not in ("+", "x", "𝑥"):
                continue
            if abs(float(font.get("size")) - 10 * 72 / 72.27) > .02:
                raise ValueError("an automatic break changed the math font size")
            lines.setdefault(round(float(ch.get("y")), 1), []).append("+" if c == "+" else "x")
    rows = ["".join(chars) for _, chars in sorted(lines.items())]
    if (len(rows) != 5 or any(row.endswith("+") for row in rows)
            or ["".join(rows[:2]), "".join(rows[2:])] != [s.replace(" ", "") for s in sums]):
        raise ValueError(("wrong rows or lost terms after wrapping", rows))
    print("AMS display policy, multi-row spacing and punctuation next to wide spaces OK")


def check_dashes(root, yulang, *, forbid=False):
    # Here TeX selects an empty discretionary after each ligature. It
    # must not add a hyphen to the dash, even if the word spans pages.
    text = ("The comparison of the lengths of the four intervals obtained from the "
            "North--South projection. The projections of the last two points agree "
            "for every triangle in the family.")
    body = text + "\n\n" + text.replace("--", "---")
    # A literal TeX hyphen allows a break before digits as well.
    stem = "We study binary operations on a finite family of intervals and use the "
    body += "\n\n" + stem + "key AB-12345 for this example."
    body += "\n\n" + stem + "tag 12-34567 for this example."
    tex = r"""\documentclass{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
OPTIONS
\begin{document}
BODY
\end{document}
"""
    yu = """use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(OPTIONSmanuscript::get())

...

BODY
"""
    source = tex.replace("OPTIONS", r"\exhyphenpenalty=10000" if forbid else "")
    draft = yu.replace("OPTIONS", "explicit_hyphen_penalty=10000, " if forbid else "")
    (root / "ref.tex").write_text(source.replace("BODY", body))
    (root / "article.yu").write_text(draft.replace("BODY", body))
    run(root, "pdflatex", "-no-shell-escape", "-interaction=batchmode", "-halt-on-error", "ref.tex")
    run(root, yulang, "article.yu", "-o", "article.pdf")
    trace = runpy.run_path(str(Path(__file__).with_name("tex-layout") / "ams_trace.py"))
    rows = trace["pdf_rows"]
    summary = trace["compare"](rows(root / "ref.pdf"), rows(root / "article.pdf"), .1)
    if summary["first"] or summary["compared"] < 275:
        raise ValueError(("compound dash", forbid, summary))
    for name in ("ref.pdf", "article.pdf"):
        text = run(root, "mutool", "draw", "-q", "-F", "txt", "-o", "-", name).decode()
        lines = [line.strip() for line in text.splitlines() if line.strip()]
        for prefix in ("AB-", "12-"):
            if any(line.endswith(prefix) for line in lines) == forbid:
                raise ValueError(("digit suffix", name, forbid, lines))
        ends = [line.split("North", 1)[1] for line in lines if "North" in line]
        if [s[0:1] for s in ends] != ["–", "—"] or any(
                not s[1:].startswith("South") if forbid else len(s) != 1 for s in ends):
            raise ValueError(("ink after dash", name, forbid, ends))
    print(f"AMS compound dashes, forbid={forbid} OK")


def check_reference_names(root, yulang, lower, upper, linked, *, figure=False, place="htbp", skip=None):
    # "Table" is about 0.83 pt wider at 10 pt when cleveref uppercases
    # the T in its own group. The ordinary word must retain its pair kern.
    commands, settings = [], []
    for name, cmd, option in [(lower, "crefname", ""), (upper, "Crefname", ", capital=true")]:
        if name:
            commands.append(rf"\{cmd}{{table}}{{{name}}}{{{name}s}}")
            settings.append(rf'\ref_name("table", "{name}", plural="{name}s"{option})')
    if linked:
        settings.insert(0, r"\ref_style(linked=true)")
    tex = r"""\documentclass{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\usepackage[hidelinks]{hyperref}
\usepackage[OPTIONS]{cleveref}
NAMES
\begin{document}
\begin{table}[htbp]\centering\caption{Values.}\label{data}\end{table}

Table and \Cref{data} appear here.

Compare \cref{data} with Table.
\end{document}
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(manuscript::get())

...

NAMES

\table_block(place="htbp"):
    \tablecaption(ref="data"):
        Values.

Table and \Cref:data; appear here.

Compare \cref:data; with Table.
"""
    # A float at the very start of the document changes topskip and
    # prevdepth. Check the first baseline of both caption and body.
    package = r"\usepackage{float}" if place == "H" else ""
    if skip is not None:
        package += rf"\abovecaptionskip={skip}pt\belowcaptionskip={skip}pt"
        yu = yu.replace("amsart(", f"amsart(above_caption_skip={skip}, below_caption_skip={skip}, ")
    if figure:
        tex = tex.replace("{table}", "{figure}")
        yu = yu.replace("table_block", "figure_block").replace("tablecaption", "figcaption")
    tex = tex.replace("htbp", place).replace("OPTIONS", "nameinlink" if linked else "")
    tex = tex.replace("NAMES", "\n".join([*commands, package]))
    yu = yu.replace("htbp", place)
    (root / "ref.tex").write_text(tex)
    (root / "article.yu").write_text(yu.replace("NAMES", "\n\n".join(settings)))
    for name in ("article.pdf", "returned.tex"):
        run(root, yulang, "article.yu", "-o", name)
    source = (root / "returned.tex").read_text()
    names = [s for s in source.splitlines() if s.startswith((r"\crefname{", r"\Crefname{"))]
    if names != commands or r"\Cref{data}" not in source or r"\cref{data}" not in source:
        raise ValueError(("incorrect reference declarations", commands, names))
    for name in ("ref.tex", "returned.tex"):
        for _ in range(2):
            run(root, "pdflatex", "-no-shell-escape", "-interaction=batchmode", "-halt-on-error", name)
    trace = runpy.run_path(str(Path(__file__).with_name("tex-layout") / "ams_trace.py"))
    rows = trace["pdf_rows"]
    ref = rows(root / "ref.pdf")
    for name in ("article.pdf", "returned.pdf"):
        summary = trace["compare"](ref, rows(root / name), .1)
        if summary["first"] or summary["compared"] < 50:
            raise ValueError((commands, linked, name, summary))
    print(f"AMS reference names {lower}/{upper}, nameinlink={linked}, {figure=}, {place=}, {skip=} OK")


def check_captions(root, yulang, size, custom=False, objects=False, float_case=None, fixed=None):
    # A short caption can be wider than the measure of a multi-line
    # caption. Include both cases and consecutive figures to check skips.
    captions = [
        "A short caption.",
        "A finite family of points in the ball and the segments connecting them to the centers "
        "of the two smaller balls. The two vertical lines indicate the boundaries of the intervals.",
        "The spacing before the rows depends on the table caption.",
    ]
    tex = r"""\documentclass[SIZEpt]{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\begin{document}
The first line.
"""
    yu = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(size=SIZE, manuscript::get())

...

The first line.

"""
    place = "htbp"
    selected = list(range(len(captions)))
    tail = "The last line.\n"
    page = 1
    separated = False
    caption_last = False
    if float_case:
        # Leave room for the text of a paragraph after a call to a
        # figure that cannot fit. At 12 pt the last line fits exactly.
        index, place, count, page = float_case
        separated = index == "separated"
        caption_last = index == "caption-last"
        selected = [0, 2] if separated or index == "pair" else [2 if caption_last else index]
        objects = True
        first = "\n\n".join(f"Text before the float number {i}." for i in range(1, count+1))
        # The depth of the previous line matters when the text column
        # resumes after a float. End it with a descender.
        first += " A long wing."
        tail = "\n\n".join(f"Text after the float number {i}." for i in range(1, 20)) + "\n"
        tex = tex.replace("The first line.", first + "\n")
        yu = yu.replace("The first line.", first)
        if place == "H":
            tex = tex.replace(r"\begin{document}", "\\usepackage{float}\n\\begin{document}")
    if objects:
        tex = tex.replace(r"\begin{document}", "\\usepackage{tikz}\n\\begin{document}")
        yu = ("use std::mark::sketch::{*, sketch, segment}\n"
              "use std::mark::tabular::{*, table, row}\n" + yu)
    placements = []
    for i in selected:
        value = captions[i]
        kind, cmd = ("table", "tablecaption") if i == 2 else ("figure", "figcaption")
        if separated and i == 2:
            # A heading and its paragraph still fit before either box.
            # The next page starts with both floats in source order.
            tex += "\\section{In between}\nA line between the two calls.\n\n"
            yu += "# In between\n\nA line between the two calls.\n\n"
            place = "t"
        placements.append(rf"\begin{{{kind}}}[{place}]")
        tex += rf"\begin{{{kind}}}[{place}]\centering"
        yu += f'\\{kind}_block(place="{place}"):\n'
        if objects and kind == "figure":
            tex += "\n\\begin{tikzpicture}\n"
            yu += "    \\sketch:\n"
            for start, end in [((0, 0), (4, 0)), ((0, 0), (0, 3)), ((0, 3), (4, 0))]:
                tex += f"\\draw {start} -- {end};\n"
                yu += f"        \\segment({start}, {end})\n\n"
            tex += "\\end{tikzpicture}\n"
        label = rf"\caption{{{value}}}\label{{item{i}}}"
        caption = f'    \\{cmd}(ref="item{i}"):\n        {value}\n\n'
        if objects and kind == "table":
            tabular = "\\begin{tabular}{lr}\n"
            rows = "    \\table[l,r]:\n"
            for side, length in [("Side", "Length"), ("Vertical", 3), ("Horizontal", 4), ("Diagonal", 5)]:
                tabular += f"{side} & {length}\\\\\n"
                rows += f"        \\row[{side} & {length}]\n\n"
            tabular += "\\end{tabular}\n"
            label = tabular + label if custom or caption_last else label + "\n" + tabular
            caption = rows + caption if custom or caption_last else caption + rows
        tex += label + rf"\end{{{kind}}}" + "\n\n"
        yu += caption
    if caption_last:
        # An in-text table fits, but the next line owns the following
        # display. Do not tie this entire group to the table's footer.
        tex += "Define\n\\[x = \\frac{1}{2}.\\]\n\n"
        yu += "Define\n\n$$ x = frac(1,2). $$\n\n\\new_paragraph()\n\n"
    lengths = [r"\setlength{\captionindent}{18.5pt}",
               r"\setlength{\abovecaptionskip}{7.5pt}",
               r"\setlength{\belowcaptionskip}{0pt}"]
    if custom:
        tex = tex.replace(r"\begin{document}", "\n".join(lengths + [r"\begin{document}"]))
        yu = yu.replace("amsart(", "amsart(caption_indent=18.5, above_caption_skip=7.5, below_caption_skip=0, ")
    gaps = ("intextsep", "textfloatsep", "floatsep")
    if fixed is not None:
        skips = [rf"\setlength{{\{key}}}{{{value}pt}}" for key, value in zip(gaps, fixed)]
        tex = tex.replace(r"\begin{document}", "\n".join(skips + [r"\begin{document}"]))
        a, b, c = fixed
        yu = yu.replace("amsart(", f"amsart(in_text_sep={a}, text_float_sep={b}, float_sep={c}, ")
    (root / "ref.tex").write_text(tex.replace("SIZE", str(size)) + tail + "\\end{document}\n")
    (root / "article.yu").write_text(yu.replace("SIZE", str(size)) + tail)
    for name in ("article.pdf", "returned.tex"):
        run(root, yulang, "article.yu", "-o", name)
    for name in ("ref.tex", "returned.tex"):
        run(root, "pdflatex", "-no-shell-escape", "-interaction=batchmode", "-halt-on-error", name)
    source = (root / "returned.tex").read_text()
    if (source.count(r"\caption{") != len(selected)
            or not all(rf"\label{{item{i}}}" in source for i in selected)
            or any(source.count(key) != n for key, n in Counter(placements).items())):
        raise ValueError("missing structured float caption or label")
    figures = sum(i != 2 for i in selected)
    if objects:
        if (source.count(r"\draw (0,0) -- (4,0);") != figures
                or (r"\begin{tabular}{lr}" in source) != (2 in selected) or r"\makebox" in source):
            raise ValueError(("expected ordinary centered TikZ and tabular environments", source))
    if any((line in source) != custom for line in lengths):
        raise ValueError("incorrect caption settings in TeX")
    if (any(line not in source for line in skips) if fixed is not None
            else any(rf"\setlength{{\{key}}}" in source for key in gaps)):
        raise ValueError("incorrect float separation in TeX")
    trace = runpy.run_path(str(Path(__file__).with_name("tex-layout") / "ams_trace.py"))
    rows = trace["pdf_rows"]
    ref = rows(root / "ref.pdf")
    for name in ("article.pdf", "returned.pdf"):
        summary = trace["compare"](ref, rows(root / name), .5)
        if summary["first"] or summary["compared"] < 210:
            raise ValueError((size, name, summary))
        if objects and figures:
            before, after = segments(root, "ref.pdf", page), segments(root, name, page)
            if (len(before) != 3*figures or len(after) != 3*figures
                    or any(abs(a-b) > .05 for r, s in zip(before, after) for a, b in zip(r, s))):
                raise ValueError((name, "unlabelled diagrams differ", before, after))
    print(f"{size} pt AMS figure and table captions [{place}] {'(custom) ' if custom else ''}OK")


def horizontal_rules(root, name):
    # pdfTeX strokes a line and Yumark fills a rectangle, so compare
    # their physical centre lines and the width of the ink.
    data = run(root, "mutool", "draw", "-q", "-F", "trace", "-o", "-", name, "1")
    return [rule_dimensions(p) for p in ET.fromstring(data).iter() if p.tag in ("stroke_path", "fill_path")]


def credit_rule(root, name):
    paths = horizontal_rules(root, name)
    if len(paths) != 1:
        raise ValueError((name, "expected one footnote rule", len(paths)))
    return paths[0]


def rule_dimensions(path):
    a, b, c, d, e, f = map(float, path.get("transform").split())
    points = [(float(p.get("x")), float(p.get("y"))) for p in path
              if p.tag in ("moveto", "lineto")]
    xs = [a*x + c*y + e for x, y in points]
    ys = [b*x + d*y + f for x, y in points]
    thickness = (abs(d) * float(path.get("linewidth")) if path.tag == "stroke_path"
                 else max(ys) - min(ys))
    return min(xs), max(xs), (min(ys) + max(ys)) / 2, thickness


def proof_marks(root, file):
    xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", file)
    return [(i, float(ch.get("x")), float(ch.get("y")))
            for i, page in enumerate(ET.fromstring(xml).findall("page"))
            for ch in page.iter("char") if ch.get("c") == "□"]


def check(root, yulang, count, *, sections=False, custom=False, optical=None, operators=False,
          inline=False, statements=False, rich=False, lists=False, wide=False, literals=False,
          multiline=False, quoted=False, authors=False, spacing=None, lmodern=False,
          no_abstract=False, extensions=False, runin=False, manual=False, relations=False,
          paragraph=None, abstract=None, credit=0, dash=None):
    # Keep every paragraph on one line to isolate vertical page composition.
    labels = [f"Row {i:03d} is a short paragraph about intervals." for i in range(1, count + 1)]
    tex, yu = TEX, YUMARK
    if optical:
        tex = tex.replace("10pt", f"{optical}pt")
        yu = yu.replace("std::mark::ams::*", "std::mark::ams::article::*").replace(
            "write_article manuscript::get()", f"amsart(size={optical}, manuscript::get())")
    if credit:
        # The rule is absent from the page builder's goal. It is inserted
        # by the output routine and can overflow after the cut is fixed.
        notes = [f"Row {i} of the author credits." for i in range(1, credit + 1)]
        tex = tex.replace(r"\begin{document}", "\\thanks{" + r"\\".join(notes) + "}\n\\begin{document}")
        yu = "use std::mark::print::*\n" + yu.replace(
            r"\abstract:", "\\thanks:\n    " + r"\newline()".join(notes) + "\n\n\\abstract:")
    if no_abstract:
        # The title's last trivlist contributes flexible glue only when
        # the article has no abstract. A second heading splits that glue.
        start = tex.index(r"\begin{abstract}")
        tex = tex[:start] + tex[tex.index(r"\maketitle"):]
        yu = yu[:yu.index(r"\abstract:")] + "\n" + yu[yu.index("# Introduction"):]
        if rich:
            tex = tex.replace(r"\author{Temi Narita}", r"\date{10 October 2026.}")
            yu = yu.replace(r"\author: Temi Narita", r"\date: 10 October 2026.")
    if operators:
        yu = "use std::mark::ams::math::{*, align}\n" + yu
    if extensions:
        tex, yu = extension_formulas(tex, yu, lmodern)
    if relations:
        tex, yu = definition_signs(tex, yu, lmodern)
    if paragraph:
        tex, yu = line_costs(tex, yu, paragraph)
    if abstract:
        tex, yu = abstract_math(tex, yu, abstract)
    if runin:
        tex, yu = runin_sections(tex, yu)
    if manual:
        tex, yu = manual_list(tex, yu, rich)
    if inline:
        yu = "use std::mark::ams::math::{*, align}\n" + yu
        tex += inline_formulas(True)
        yu += inline_formulas(False)
    if statements:
        tex, yu = theorem_article(tex, yu, optical, rich)
    if lists:
        tex, yu = list_article(tex, yu, rich)
    if wide:
        tex, yu = wide_alignments(tex, yu, optical, rich)
    if literals:
        tex, yu = literal_conditions(tex, yu)
    if quoted:
        tex, yu = quotes(tex, yu)
    if authors:
        tex, yu = coauthors(tex, yu)
    if spacing:
        tex, yu = optical_spacing(tex, yu, spacing, lmodern)
    if dash:
        # The dash costs an explicit hyphen penalty even as a ligature.
        # This title fits in two balanced lines without paying it.
        title = f"A Metric Pairing and a Comparison of North{dash}South Projections"
        tex = tex.replace("Notes on intervals", title)
        yu = yu.replace("Notes on intervals", title)
    if multiline:
        # Importers may retain blank lines in a scoped declaration. An
        # explicit line break in the same role should behave identically.
        tex = tex.replace(r"\title{Notes on intervals}",
                          r"\title[Intervals]{Notes on intervals\\A second line}")
        tex = tex.replace(r"\author{Temi Narita}",
                          r"\author[Narita]{Temi Narita\\Research Institute}")
        yu = "use std::mark::print::*\n" + yu.replace(r"\title: Notes on intervals", r"""\title(short="Intervals"):
    Notes on intervals

    A second line
""")
        yu = yu.replace(r"\author: Temi Narita",
                        r'\author(short="Narita"){Temi Narita\newline()Research Institute}')
    if custom:
        tex = tex.replace(r"\begin{document}", r"""\linespread{1.25}
\setlength{\normalparindent}{0pt}
\setlength{\parindent}{\normalparindent}
\setlength{\emergencystretch}{1.5em}
\raggedbottom
\begin{document}""")
        yu = yu.replace("std::mark::ams::*", "std::mark::ams::article::*").replace(
            "write_article manuscript::get()",
            'amsart(layout="yumark", page_breaks="tex", leading=15, indent=0, '
            'ragged_bottom=true, emergency_stretch=1.5, manuscript::get())')
    for number, label in enumerate(labels):
        if operators:
            formula, source = limits(number)
            tex += formula
            yu += source
            continue
        if sections and number and number % (13 if optical else 40) == 0:
            tex += "\\section{Auxiliary section " + str(number) + "}\n"
            yu += "# Auxiliary section " + str(number) + "\n\n"
        tex += label + "\n\n"
        yu += label + "\n\n"
    (root / "ref.tex").write_text(tex + "\\end{document}\n", encoding="utf-8")
    (root / "article.yu").write_text(yu, encoding="utf-8")
    run(root, "pdflatex", "-no-shell-escape", "-interaction=batchmode",
        "-halt-on-error", "ref.tex")
    run(root, yulang, "article.yu", "-o", "article.pdf")
    if optical:
        # Include small caps, bold titles, running heads and page numbers.
        trace = runpy.run_path(str(Path(__file__).with_name("tex-layout") / "ams_trace.py"))
        rows = trace["pdf_rows"]
        summary = trace["compare"](rows(root / "ref.pdf"), rows(root / "article.pdf"), 0.5)
        if statements:
            marks = proof_marks(root, "ref.pdf")
            actual = proof_marks(root, "article.pdf")
            if (len(marks) != (2 if rich else 28) or len(marks) != len(actual)
                    or any(i != j or max(abs(x - u), abs(y - v)) > .5
                           for (i, x, y), (j, u, v) in zip(marks, actual))):
                raise SystemExit(f"{optical} pt proof end marks differ: {marks} vs {actual}")
        expected = (310 if rich else 3000) if statements else (350 if operators or inline else 6000)
        if lists:
            expected = 700
        if wide:
            expected = 480
        if literals:
            expected = 270
        if no_abstract:
            expected = 3500
        if extensions:
            expected = 190
        if credit:
            expected = 2400
            log = (root / "ref.log").read_text(errors="replace")
            if (r"Overfull \vbox" in log) != (credit == 3 and optical in (10, 11)):
                raise SystemExit(f"{optical} pt did not exercise the expected credit placement")
            ref = credit_rule(root, "ref.pdf")
            got = credit_rule(root, "article.pdf")
            if max(abs(x-y) for x, y in zip(ref, got)) > .08:
                raise SystemExit(f"{optical} pt footnote rule differs: {ref} vs {got}")
        if dash or multiline or quoted or authors or spacing or runin or manual or relations or paragraph or abstract:
            if abstract:
                expected = 350
            elif paragraph:
                expected = 2050
            elif relations:
                expected = 820
            elif manual:
                expected = 600 if rich else 1500
            else:
                expected = 750 if runin else 990 if spacing else 475 if quoted else 250 if authors else 100
            run(root, yulang, "article.yu", "-o", "returned.tex")
            if dash and f"North{dash}South" not in (root / "returned.tex").read_text():
                raise SystemExit("changed a dash in the returned title")
            if manual:
                source = (root / "returned.tex").read_text(encoding="utf8")
                width = "99" if rich else "12"
                if r"\begin{thebibliography}{" + width + "}" not in source:
                    raise SystemExit("lost the bibliography label width")
            if lmodern:
                source = (root / "returned.tex").read_text(encoding="utf8")
                if source.count(r"\usepackage{lmodern}") != 1:
                    raise SystemExit("missing or duplicated Latin Modern in returned article")
            if authors:
                source = (root / "returned.tex").read_text(encoding="utf8")
                if source.count(r"\author[") != 4 or r"\text{}" in source:
                    raise SystemExit("Expected four authors with short forms")
            if quoted:
                source = (root / "returned.tex").read_text(encoding="utf8")
                for marker in (r"\begin{quotation}", r"\begin{quote}", r"\small", r"\noindent"):
                    if marker not in source:
                        raise SystemExit(f"missing {marker} in the returned article")
            run(root, "pdflatex", "-no-shell-escape", "-interaction=batchmode",
                "-halt-on-error", "returned.tex")
            exported = trace["compare"](rows(root / "ref.pdf"), rows(root / "returned.pdf"), .5)
            if exported["first"] or exported["compared"] < expected:
                raise SystemExit(f"{optical} pt exported article differs: {exported}")
        if summary["first"] or summary["compared"] < expected:
            raise SystemExit(f"{optical} pt comparison failed: {summary}")
        print(f"{optical} pt, {summary['matching']} lines, {summary['compared']} letters "
              f"and digits, max difference {summary['maximum']:.3f} bp")
        return
    pages, expected = measure(root, "ref.pdf", labels)
    actual_pages, actual = measure(root, "article.pdf", labels)
    if pages < 3:
        raise ValueError("Reference must exercise at least three pages")
    for name, positions in (("amsart", expected), ("Yumark", actual)):
        rows = Counter(positions[label][0] for label in labels)
        print(f"{name:6} paragraphs per page {list(rows.values())}")
    errors = []
    if pages != actual_pages:
        errors.append(f"Expected {pages} pages, got {actual_pages}")
    for label, (page, y) in expected.items():
        other_page, other_y = actual[label]
        if page != other_page or abs(y - other_y) > TOLERANCE:
            errors.append(f"{label!r} expected p.{page} at {y:.3f} bp, "
                          f"got p.{other_page} at {other_y:.3f} bp")
    if errors:
        raise SystemExit(f"{len(errors)} differences\n" + "\n".join(errors[:5]))
    dy = max(abs(y - actual[label][1]) for label, (_, y) in expected.items())
    print(f"All {count} paragraphs and front matter match over {pages} pages, "
          f"maximum baseline difference {dy:.3f} bp")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--optical", action="store_true",
                        help="also check letter and digit positions for all five class sizes")
    args = parser.parse_args()
    executable = os.getenv("YULANG", "yulang")
    path = shutil.which(executable)
    if path is None:
        raise SystemExit(f"Cannot find {executable}")
    # Changing the length of the tail should not rebalance earlier pages.
    for count in (163, 103):
        with tempfile.TemporaryDirectory() as tmp:
            check(Path(tmp), Path(path).resolve(), count)
    # Stretchable skips distinguish page-local selection from a global
    # balance. Overriding only the page algorithm must honor the same cuts.
    for custom in (False, True):
        with tempfile.TemporaryDirectory() as tmp:
            check(Path(tmp), Path(path).resolve(), 181, sections=True, custom=custom)
    if args.optical:
        for extra in (0, 2):
            with tempfile.TemporaryDirectory() as tmp:
                check_last_item(Path(tmp), Path(path).resolve(), extra)
        for amount, unit, compact in [("2", "lines", False), ("10", "points", False),
                                      ("-1.5", "lines", True)]:
            with tempfile.TemporaryDirectory() as tmp:
                check_page_height(Path(tmp), Path(path).resolve(), amount, unit, compact)
        for size in range(8, 13):
            for lmodern in (False, True):
                with tempfile.TemporaryDirectory() as tmp:
                    check_accent_styles(Path(tmp), Path(path).resolve(), size, lmodern)
                with tempfile.TemporaryDirectory() as tmp:
                    check_sans_expressions(Path(tmp), Path(path).resolve(), size, lmodern)
        for right in (False, True):
            with tempfile.TemporaryDirectory() as tmp:
                check_set_tag(Path(tmp), Path(path).resolve(), right)
        for size, lmodern in [(8, False), (11, False), (12, True)]:
            with tempfile.TemporaryDirectory() as tmp:
                check_colons(Path(tmp), Path(path).resolve(), size, lmodern)
        for size, lm, mt in [(8, False, True), (10, False, False), (11, True, True), (12, True, True)]:
            with tempfile.TemporaryDirectory() as tmp:
                check_fixed_fences(Path(tmp), Path(path).resolve(), size, lm, mt)
        for case in (check_starred_labels, check_appendix_contents, check_numeric_bibliography,
                     check_bib_math, check_same_author, check_bib_stretch,
                     check_citation_brackets,
                     check_tjm, check_address, check_proof_fill, check_statement_color,
                     check_end_display_ink, check_ams_inked_citations,
                     check_final_color_space, check_overlaid_relations,
                     check_accented_operators, check_text_accents, check_typewriter_words,
                     check_script_radicals, check_short_radicals, check_assembled_radicals, check_repeated_displays,
                     check_scripted_fences, check_power_fences, check_tall_pairs,
                     check_scalable_norms, check_middle_bars, check_align_columns, check_long_arrow_limits,
                     check_variant_limits,
                     check_paragraph_table, check_narrow_table, check_table_row_alignment,
                     check_congruences, check_vertical_displays,
                     check_display_policy, check_array_styles,
                     check_inline_fences, check_heading_list, check_runin_counter,
                     check_ams_ties, check_display_word_space, check_ligature_breaks, check_nested_spacing,
                     check_final_protrusion, check_lower_arrows,
                     check_abstract_measure, check_local_emergency_stretch, check_textup_correction,
                     check_compound_slashes, check_theorem_number, check_reference_expansion,
                     check_operator_expansion, check_proof_labels, check_citation_expansion,
                     check_database_expansion, check_manual_amsplain,
                     check_nested_operator_fences,
                     check_list_displays, check_list_points, check_item_terms,
                     check_item_microtype, check_split_equation, check_ams_relations):
            with tempfile.TemporaryDirectory() as tmp:
                case(Path(tmp), Path(path).resolve())
        for forbid in (False, True):
            with tempfile.TemporaryDirectory() as tmp:
                check_dashes(Path(tmp), Path(path).resolve(), forbid=forbid)
        for size, kind in [(10, "plain"), (11, "left"), (11, "right"), (12, "tall"), (11, "rows")]:
            with tempfile.TemporaryDirectory() as tmp:
                check_opening_display(Path(tmp), Path(path).resolve(), size, kind)
        for lower, upper, linked in [(None, None, False), ("Table", None, False),
                                     ("table", None, True), (None, "Table", True),
                                     ("tab.", "Table", False)]:
            with tempfile.TemporaryDirectory() as tmp:
                check_reference_names(Path(tmp), Path(path).resolve(), lower, upper, linked)
        for figure, place, skip in [(True, "htbp", None), (False, "t", 0), (True, "H", 4)]:
            with tempfile.TemporaryDirectory() as tmp:
                check_reference_names(Path(tmp), Path(path).resolve(), None, None, False,
                                      figure=figure, place=place, skip=skip)
        for dash in ("-", "--", "---"):
            with tempfile.TemporaryDirectory() as tmp:
                check(Path(tmp), Path(path).resolve(), 2, optical=10, dash=dash)
        for size in range(8, 13):
            with tempfile.TemporaryDirectory() as tmp:
                check_ellipsis(Path(tmp), Path(path).resolve(), size)
            with tempfile.TemporaryDirectory() as tmp:
                check_tags(Path(tmp), Path(path).resolve(), size)
            with tempfile.TemporaryDirectory() as tmp:
                check_captions(Path(tmp), Path(path).resolve(), size)
        with tempfile.TemporaryDirectory() as tmp:
            check_captions(Path(tmp), Path(path).resolve(), 11, custom=True)
        for custom in (False, True):
            with tempfile.TemporaryDirectory() as tmp:
                check_captions(Path(tmp), Path(path).resolve(), 11, custom=custom, objects=True)
        for case in [(1, "htbp", 36, 2), (2, "htbp", 36, 2),
                     (1, "t", 14, 1), (2, "t", 14, 1), (1, "H", 14, 1), (2, "H", 14, 1)]:
            with tempfile.TemporaryDirectory() as tmp:
                check_captions(Path(tmp), Path(path).resolve(), 12 if case[1] == "htbp" else 10, float_case=case)
        for fixed in (None, (6.25, 18.5, 4), (0, 0, 0)):
            with tempfile.TemporaryDirectory() as tmp:
                check_captions(Path(tmp), Path(path).resolve(), 10, custom=True,
                               float_case=("pair", "t", 4, 1), fixed=fixed)
        with tempfile.TemporaryDirectory() as tmp:
            check_captions(Path(tmp), Path(path).resolve(), 10, float_case=("separated", "htbp", 40, 2))
        with tempfile.TemporaryDirectory() as tmp:
            check_captions(Path(tmp), Path(path).resolve(), 10, float_case=("caption-last", "ht", 40, 1))
        with tempfile.TemporaryDirectory() as tmp:
            check_captions(Path(tmp), Path(path).resolve(), 11, custom=True, objects=True, fixed=(6.25, 18.5, 4))
        with tempfile.TemporaryDirectory() as tmp:
            check_captions(Path(tmp), Path(path).resolve(), 11, float_case=(1, "htbp", 4, 1), fixed=(0, 0, 0))
        for size, lines in [(10, 1), (10, 3), (11, 3), (12, 3)]:
            with tempfile.TemporaryDirectory() as tmp:
                check(Path(tmp), Path(path).resolve(), 63, credit=lines, optical=size)
        for size in (10, 11, 12):
            with tempfile.TemporaryDirectory() as tmp:
                check_credits(Path(tmp), Path(path).resolve(), size)
        with tempfile.TemporaryDirectory() as tmp:
            check_credits(Path(tmp), Path(path).resolve(), 10, revised=True)
        for mode in ("long", "short", "wide", "end"):
            with tempfile.TemporaryDirectory() as tmp:
                check(Path(tmp), Path(path).resolve(), 0, abstract=mode, optical=10)
        # The negative penalty splits INTERVALS between R and V. The
        # TeX width of that kern pair changes when the dash is selected.
        for mode in ("sloppy", "initial", "adjacent", "negative", "hyphen", "literal"):
            with tempfile.TemporaryDirectory() as tmp:
                check(Path(tmp), Path(path).resolve(), 0, paragraph=mode, optical=10)
        # The last baseline fits, but adding its depth at the final fill
        # overflows the target height by 0.58pt. Stretch the section skip.
        with tempfile.TemporaryDirectory() as tmp:
            check(Path(tmp), Path(path).resolve(), 0, paragraph="hyphen", optical=11)
        for size, mode, right, lm in [(11, "microtype", False, True),
                                       (11, "microtype", True, True),
                                       (10, "protrusion", False, False),
                                       (10, "expansion", True, False)]:
            with tempfile.TemporaryDirectory() as tmp:
                check_tag_protrusion(Path(tmp), Path(path).resolve(), size, mode, right, lm)
        for size in (10, 11, 12):
            for lmodern in (False, True):
                with tempfile.TemporaryDirectory() as tmp:
                    check_script_expansion(Path(tmp), Path(path).resolve(), size, lmodern)
        for size in range(8, 13):
            for mode in ("microtype", "expansion", "protrusion"):
                for lmodern in (False, True):
                    with tempfile.TemporaryDirectory() as tmp:
                        check(Path(tmp), Path(path).resolve(), 0, spacing=mode,
                              optical=size, lmodern=lmodern)
            with tempfile.TemporaryDirectory() as tmp:
                check(Path(tmp), Path(path).resolve(), 1, multiline=True, optical=size)
            with tempfile.TemporaryDirectory() as tmp:
                check(Path(tmp), Path(path).resolve(), 0, runin=True, optical=size)
            for sample in (False, True):
                with tempfile.TemporaryDirectory() as tmp:
                    check(Path(tmp), Path(path).resolve(), 0, manual=True, rich=sample, optical=size)
            with tempfile.TemporaryDirectory() as tmp:
                check(Path(tmp), Path(path).resolve(), 0, quoted=True, optical=size)
            with tempfile.TemporaryDirectory() as tmp:
                check(Path(tmp), Path(path).resolve(), 0, authors=True, optical=size)
            with tempfile.TemporaryDirectory() as tmp:
                check(Path(tmp), Path(path).resolve(), 173, sections=True, optical=size)
            with tempfile.TemporaryDirectory() as tmp:
                check(Path(tmp), Path(path).resolve(), 100, sections=True, optical=size,
                      no_abstract=True, rich=size in (9, 11))
            with tempfile.TemporaryDirectory() as tmp:
                check(Path(tmp), Path(path).resolve(), 3, operators=True, optical=size)
            for lmodern in (False, True):
                with tempfile.TemporaryDirectory() as tmp:
                    check(Path(tmp), Path(path).resolve(), 0, extensions=True,
                          optical=size, lmodern=lmodern)
                with tempfile.TemporaryDirectory() as tmp:
                    check(Path(tmp), Path(path).resolve(), 0, relations=True,
                          optical=size, lmodern=lmodern)
            with tempfile.TemporaryDirectory() as tmp:
                check(Path(tmp), Path(path).resolve(), 0, inline=True, optical=size)
            with tempfile.TemporaryDirectory() as tmp:
                check(Path(tmp), Path(path).resolve(), 0, literals=True, optical=size)
            for rich in (False, True):
                with tempfile.TemporaryDirectory() as tmp:
                    check(Path(tmp), Path(path).resolve(), 0, statements=True, rich=rich, optical=size)
                with tempfile.TemporaryDirectory() as tmp:
                    check(Path(tmp), Path(path).resolve(), 0, lists=True, rich=rich, optical=size)
                with tempfile.TemporaryDirectory() as tmp:
                    check(Path(tmp), Path(path).resolve(), 0, wide=True, rich=rich, optical=size)
