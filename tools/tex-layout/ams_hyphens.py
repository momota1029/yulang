#!/usr/bin/env python3
"""Compare US English exception words in amsart and article using pdfLaTeX.

Read words from a TeX Live installation. Only the measured differences go
into Yumark's class table. No user input or external documents are loaded.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


def words():
    cls = Path(subprocess.check_output(["kpsewhich", "amsart.cls"], text=True).strip())
    data = cls.read_text(encoding="utf-8")
    names = re.findall(r"\\hyphenation\{([a-zA-Z\s-]+)\}", data)
    result = {word.replace("-", "").lower() for row in names for word in row.split()}
    if not result or not all(re.fullmatch("[a-z]+", word) for word in result):
        raise ValueError("expected English exception words in amsart.cls")
    return sorted(result)


def positions(root, style, names):
    document = r"\documentclass{" + style + "}\n\\begin{document}\n"
    document += "".join(r"\typeout{WORD " + word + r"}\showhyphens{" + word + "}\n"
                        for word in names)
    document += "x\n\\end{document}\n"
    source = root / f"{style}.tex"
    source.write_text(document, encoding="ascii")
    subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode",
                    source.name], cwd=root, timeout=30, check=True, capture_output=True,
                   env=dict(os.environ, max_print_line="1024"))
    log = source.with_suffix(".log").read_text(errors="replace")
    values = dict(re.findall(r"WORD ([a-z]+)\n.*?\\OT1/cmr/m/n/10 ([a-z-]+)", log, re.S))
    for word in names:
        if values.get(word, "").replace("-", "") != word:
            raise ValueError(f"cannot read {style} result for {word}")
    return values


def exceptions():
    with tempfile.TemporaryDirectory() as tmp:
        names = words()
        plain = positions(Path(tmp), "article", names)
        ams = positions(Path(tmp), "amsart", names)
    return "".join(ams[w] + "\n" for w in names if plain[w] != ams[w])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print", dest="show", action="store_true",
                        help="write the measured entries to stdout")
    options = parser.parse_args()
    table = exceptions()
    if options.show:
        print(table, end="")
    else:
        output = (Path(__file__).resolve().parents[2] /
                  "crates/yu-core/src/typeset/pdf/words/amsart.txt")
        if table != output.read_text(encoding="ascii"):
            raise SystemExit("amsart hyphenation has changed, compare with --print")
        print(f"{len(table.splitlines())} amsart hyphenation differences OK")
