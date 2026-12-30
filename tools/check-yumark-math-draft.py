"""Compare a synthetic TeX draft with an independent Yumark article.

Run with yulang and yumark_canvas on PATH and YUMARK_FONTS configured.
Poppler's pdftoppm is only needed if the PDF bytes differ.
"""
import json
from pathlib import Path
import subprocess
import tempfile


TEX = r"""\documentclass{article}
\renewcommand{\L}{\mathcal{L}}
\newcommand{\R}{\mathbb{R}}
\DeclareMathOperator{\supp}{supp}
\newcommand{\kf}{d_{\operatorname{KF}}}
\newcommand{\dinf}[1]{d^{#1}_{\infty}}
\newcommand{\haus}[1]{\left(#1\right)_H}
\begin{document}
\section{Notation}
Set $\L\subset\R$. Compare $\supp(x)$ and $\kf(x,y)$.

\[
\dinf{p}(x,y)\leq\haus{\kf}(x,y)
\]

An interval $[0,1)$ and another $(a,b]$.

\[
\left\{x\mid\begin{array}{l}x\in[0,1),\\x\mapsto x/2\end{array}\right\}
\quad (x\in\R)\qquad\text{at $1$}
\]
\end{document}
"""

HAND = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*

my support = '$op("supp")$
my first = '$d_(op("KF"))$
my indexed power = '$d^(\power;)_(∞)$
my second metric = '$(\metric;)_H$
write_article manuscript::get()

...

# Notation

Set $cal(L)⊂bb(R)$. Compare $\support;(x)$ and $\first;(x,y)$.

$$indexed(p)(x,y)≤second(\first;)(x,y)$$

An interval $[0,1)$ and another $(a,b]$.

$$lr(brace.l x mid stack(x in [0,1),; x mapsto x slash 2) brace.r) quad (x in bb(R)) wide lr("at "1)$$
"""


def run(root, *args, request=None):
    result = subprocess.run(
        args, cwd=root, capture_output=True, timeout=60,
        input=None if request is None else json.dumps(request).encode() + b"\n",
    )
    if result.returncode:
        raise RuntimeError(f"{args} failed: {result.stderr.decode(errors='replace')}")
    return result.stdout


def draft(root):
    def convert(section):
        data = run(root, "yumark_canvas", "--tex-draft",
                   request={"source": TEX, "section": section})
        reply = json.loads(data)
        if "error" in reply:
            raise RuntimeError(reply["error"])
        return reply

    section, = convert(None)["sections"]
    result = convert(section["start"])
    math = result["map"]["math"]
    # A one-letter alphabet is written at the call site. The source
    # map keeps the exact declaration span instead of a generated name.
    definitions = {"supp", "kf", "dinf", "haus"}
    alphabets = {"L": (r"\renewcommand{\L}{\mathcal{L}}", "cal(L)"),
                 "R": (r"\newcommand{\R}{\mathbb{R}}", "bb(R)")}
    assert {d["name"] for d in math["definitions"]} == definitions
    uses = [u for f in math["formulas"] for u in f["uses"]]
    assert {u["name"] for u in uses} == definitions | alphabets.keys()
    for u in uses:
        if u["name"] in alphabets:
            declaration, call = alphabets[u["name"]]
            a, b = u["alphabet"]
            assert TEX.encode()[a:b].decode() == declaration
            assert result["source"].encode()[u["yu_start"]:u["yu_end"]].decode() == call
    assert len(math["formulas"]) == 7
    assert all("reason" not in f for f in math["formulas"])
    return result["source"]


def render(root, article):
    root.mkdir()
    source = root / "main.yu"
    source.write_bytes(article.encode())
    run(root, "yulang", source.name, "-o", "main.pdf")
    latex = article.replace("write_article manuscript::get()",
                            "use std::mark::latex::*\nwrite_latex manuscript::get()")
    source.write_bytes(latex.encode())
    run(root, "yulang", source.name, "-o", "main.tex")

    # The minimal HTML renderer needs only the math definitions and the
    # paragraphs. The article writer above handles the section heading.
    header, body = article.split("\n...\n")
    definitions = [line for line in header.splitlines()
                   if line.startswith("my ")]
    html = "\n".join([
        "use std::mark::format::*", "use std::mark::html::*", "use std::mark::math::*",
        *definitions, "say: (html {tag:0,}).render manuscript::get()", "", "...",
        body.replace("# Notation", "Notation"),
    ])
    source.write_bytes(html.encode())
    return run(root, "yulang", source.name), (root / "main.tex").read_bytes()


def check(root):
    a, b = root / "draft", root / "hand"
    markup, latex = render(a, draft(root))
    expected_markup, expected_latex = render(b, HAND)
    assert markup.count(b"<math ") == 7 and markup == expected_markup, "MathML differs"
    assert b"\\begin{equation*}" in latex and latex == expected_latex, "LaTeX differs"
    pdf = (a / "main.pdf").read_bytes()
    assert pdf.startswith(b"%PDF-")
    if pdf == (b / "main.pdf").read_bytes():
        return "identical PDF bytes"

    # PDF metadata can depend on the host. Compare every rendered page.
    def pages(directory):
        run(directory, "pdftoppm", "-r", "144", "main.pdf", "page")
        return [p.read_bytes() for p in sorted(directory.glob("page-*.ppm"))]

    actual = pages(a)
    assert actual and actual == pages(b), "PDF pages differ"
    return f"{len(actual)} identical PDF page(s) at 144 dpi"


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        comparison = check(Path(directory))
    print(f"Six macros, seven formulas, identical MathML and LaTeX, {comparison}")
