"""Exercise write_latex with yulang, pdfLaTeX, XeLaTeX and pdftotext."""
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys
import tempfile


JOURNAL = Path(__file__).resolve().parents[2] / "examples/yumark_journal/main.yu"
ENGLISH = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
use std::mark::theorem::*
use std::mark::amsmath::*
use std::mark::latex::*

my law(d: _ -> [typography, label] _) = named_statement "theorem" "Theorem" "" d
my books = [entry "data" "H. Reed. Sample A & B."]

write_latex manuscript::get()

...

\title: Normalized squares
\author: N. Doe

#:norm A pair of samples
Equation \equation_ref(total) gives the total.\note("Both inputs are real.")
The protocol \bib("data") labels the pair as follows.

\law:pair {If the pair in A&B (#1_sample) has unit length, scaling retains 100% of its first value.}

$$:total
s = x_1^2 + x_2^2
$$

$$:scale
y = x_1/sqrt(s)
$$

With $s=1$, equation \equation_ref(scale) proves \pair;. In this case

$$y=x_1$$

This also follows from \bib("data").

\bibliography(books)
"""


def typeset(engine, tex):
    # Compile the exported file by itself, with no other manuscript assets.
    folder = tex.parent / engine
    folder.mkdir()
    source = folder / tex.name
    source.write_bytes(tex.read_bytes())
    for _ in range(2):
        result = subprocess.run(
            [engine, "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", tex.name],
            cwd=folder, capture_output=True, timeout=90,
        )
        if result.returncode:
            raise RuntimeError((result.stdout + result.stderr)[-2400:].decode(errors="replace"))
    log = source.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
    for issue in ("undefined references", "undefined citations", "multiply defined",
                  "Missing character:", "Rerun to get cross-references right",
                  "referenced but does not exist", "destination with the same identifier"):
        assert issue not in log, (engine, issue)
    pdf = source.with_suffix(".pdf")
    content = subprocess.check_output(["pdftotext", "-enc", "UTF-8", pdf, "-"], timeout=30)
    text = "".join(content.decode().split())
    assert text and "??" not in text, text
    return text


def body(tex):
    source = tex.read_text(encoding="utf-8")
    assert r"\documentclass" in source and r"\end{document}" in source
    assert r"\includepdf" not in source and r"\includegraphics" not in source
    assert "<math" not in source and "<svg" not in source
    document = source.split(r"\begin{document}", 1)[1].split(r"\end{document}", 1)[0]
    labels = re.findall(r"\\label\{([^{}]+)\}", document)
    links = re.findall(r"\\(?:eq)?ref\{([^{}]+)\}", document)
    assert len(labels) == len(set(labels)) and links and set(links) <= set(labels), (labels, links)
    for part in (r"\title{", r"\author{", r"\maketitle", r"\section{", r"\footnote{"):
        assert part in document, part
    return document


def english(binary, folder):
    src = folder / "sample.yu"
    tex = src.with_suffix(".tex")
    src.write_text(ENGLISH, encoding="utf-8")
    subprocess.run([binary, src], cwd=folder.parent, check=True, timeout=90)
    assert not src.with_suffix(".pdf").exists()
    doc = body(tex)
    first, second = re.findall(r"\\eqref\{([^{}]+)\}", doc)
    assert first != second
    assert doc.index(r"\eqref{" + first + "}") < doc.index(r"\label{" + first + "}")
    assert doc.index(r"\eqref{" + second + "}") > doc.index(r"\label{" + second + "}")
    citations = re.findall(r"\\cite\{([^{}]+)\}", doc)
    assert len(citations) == 2 and citations[0] == citations[1]
    assert r"\bibitem{" + citations[0] + "}" in doc
    for part in (r"\&", r"\%", r"\#", r"\_", r"\sqrt", r"\frac",
                 "x_{1}^{2}", "x_{2}^{2}", r"\label{pair}", r"\ref{pair}"):
        assert part in doc, part
    text = typeset("pdflatex", tex)
    for phrase in ("Normalizedsquares", "Bothinputsarereal.", "A&B", "100%", "Inthiscasey=x1", "H.Reed."):
        assert phrase in text, text
    # Two numbered displays and their links. The third display is unnumbered.
    tags = Counter(re.findall(r"\(([0-9.]+)\)", text))
    assert sorted(tags.values()) == [2, 2], text
    assert text.count("Theorem") == 2 and text.count("[1]") == 3, text

    previous = tex.read_bytes()
    bad = r'\my bad = math {mathml:"<unsupported><mi>x</mi></unsupported>",};' + "\n\n" + r"Test \bad;."
    src.write_text(ENGLISH.replace("$$y=x_1$$", bad), encoding="utf-8")
    result = subprocess.run([binary, src], cwd=folder.parent, capture_output=True, text=True, timeout=90)
    assert result.returncode and "unsupported MathML element" in result.stderr, result.stderr
    assert tex.read_bytes() == previous


def japanese(binary, folder):
    src, tex = folder / "survey.yu", folder / "alt.tex"
    journal = JOURNAL.read_text(encoding="utf-8")
    src.write_text("use std::mark::latex::*\n" + journal.replace("write_journal", "write_latex"),
                   encoding="utf-8")
    subprocess.run([binary, "-o", tex.name, src], cwd=folder, check=True, timeout=90)
    assert not src.with_suffix(".tex").exists() and not src.with_suffix(".pdf").exists()
    doc = body(tex)
    assert r"\begin{tikzpicture}" in doc and r"\begin{tabular}" in doc
    assert r"\begin{abstract}" in doc and doc.count(r"\caption{") == 2
    figure, table, repeated = re.findall(r"\\ref\{([^{}]+)\}", doc)
    assert figure != table and repeated == table
    text = typeset("xelatex", tex)
    assert text.count("図1.1") == 2 and text.count("表2.1") == 3, text
    for phrase in ("岸までの距離から干潟の面積を求める", "数値は作図用の仮想データ",
                   "測線と岸の間にできる五つの台形", "台形の平行な二辺の長さの和と面積", "面積は200平方メートル"):
        assert phrase in text, text


if __name__ == "__main__":
    binary = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        for check in (english, japanese):
            directory = Path(tmp) / check.__name__
            directory.mkdir()
            check(binary, directory)
    print("Editable English and Japanese LaTeX, references, panels, output paths and error recovery OK")
