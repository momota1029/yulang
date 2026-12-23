#!/usr/bin/env python3
"""Compare the MatrixGenerics and PCAtools guide indexes with installed R and Yulang names."""

import argparse
import re
import subprocess
from collections import Counter

from check_guide import GUIDE, STD
from check_methods import declarations


def exports(rscript, package, pattern):
    script = r"""
    args <- commandArgs(trailingOnly=TRUE)
    suppressPackageStartupMessages(library(args[1], character.only=TRUE))
    n <- getNamespaceExports(args[1])
    cat(as.character(packageVersion(args[1])), sort(grep(args[2], n, value=TRUE)), sep="\n")
    """
    output = subprocess.check_output(
        [rscript, "--vanilla", "-e", script, package, pattern], text=True, timeout=120
    )
    version, *names = output.splitlines()
    return version, Counter(names)


def compare(package, version, expected, pairs, available):
    actual = Counter(r for r, _ in pairs)
    if not expected or actual != expected:
        raise AssertionError(
            f"{package}: missing {expected - actual}, extra or repeated {actual - expected}"
        )
    used = {yu for _, yu in pairs}
    if used - available:
        raise AssertionError(f"missing Yulang names: {sorted(used - available)}")
    print(f"{package} {version}: {len(actual)} R names mapped to {len(used)} Yulang names")


def check_matrix_generics(rscript):
    version, names = exports(rscript, "MatrixGenerics", "^(row|col)")
    guide = (GUIDE / "matrix-generics.md").read_text(encoding="utf-8")
    rows = re.findall(
        r"^\| `(row\w+)` \| `(col\w+)` \| `(row_\w+)` \| `(col_\w+)` \|", guide, re.MULTILINE
    )
    pairs = []
    for row, col, horizontal, vertical in rows:
        if row[3:].replace("ColSet", "RowSet") != col[3:] or horizontal[4:] != vertical[4:]:
            raise AssertionError(f"mismatched axes: {row}, {col}, {horizontal}, {vertical}")
        pairs.extend(((row, horizontal), (col, vertical)))
    compare("MatrixGenerics", version, names, pairs, {name for _, name in declarations()})


def check_pcatools(rscript):
    version, names = exports(rscript, "PCAtools", "^[A-Za-z]")
    guide = (GUIDE / "pcatools.md").read_text(encoding="utf-8")
    pairs = re.findall(r"^\| `(\w+)` \| `(\w+)` \|", guide, re.MULTILINE)
    modules = (STD / "bioc/pcatools.yu", STD / "mark/pcatools.yu")
    available = {
        name
        for source in modules
        for name in re.findall(r"^pub (\w+)", source.read_text(encoding="utf-8"), re.MULTILINE)
    }
    compare("PCAtools", version, names, pairs, available)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rscript", default="Rscript")
    args = parser.parse_args()
    check_matrix_generics(args.rscript)
    check_pcatools(args.rscript)


if __name__ == "__main__":
    main()
