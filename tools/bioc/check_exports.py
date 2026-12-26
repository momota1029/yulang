#!/usr/bin/env python3
"""Compare guide indexes with an installed R namespace or explicit source exports."""

import argparse
import re
import subprocess
import tarfile
from collections import Counter

from check_guide import GUIDE, STD
from check_methods import declarations


def source_exports(archive, package, pattern):
    # These source packages use one roxygen export per line. Never
    # evaluate package code or unpack paths from an archive here.
    with tarfile.open(archive, "r:gz") as src:
        def metadata(name):
            item = src.getmember(f"{package}/{name}")
            if not item.isfile() or item.size > 1 << 20:
                raise ValueError(f"unexpected metadata: {item.name}")
            return src.extractfile(item).read().decode("utf-8")

        info = metadata("DESCRIPTION").splitlines()
        if f"Package: {package}" not in info:
            raise ValueError(f"not a {package} source archive")
        version, = (line[9:].strip() for line in info if line.startswith("Version: "))
        names = []
        methods = set()
        for raw in metadata("NAMESPACE").splitlines():
            line = raw.strip()
            if not line.startswith("export"):
                continue
            match = re.fullmatch(r'export(Methods|Classes)?\((?:([\w.]+)|"([^"]+)")\)', line)
            if not match:
                raise ValueError(f"unsupported export in {package}: {line}")
            kind, plain, quoted = match.groups()
            name = plain or quoted
            if not re.search(pattern, name):
                continue
            if kind is None:
                names.append(name)
            elif kind == "Methods" and package == "bluster":
                # show and updateObject appear only as S4 methods. Other
                # methods can share a name with a directly exported generic.
                methods.add(name)
        names.extend(methods.difference(names))
    return version, Counter(names)


def exports(rscript, package, pattern, archive=None):
    if archive:
        return source_exports(archive, package, pattern)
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


def check_matrix_generics(rscript, archive=None):
    version, names = exports(rscript, "MatrixGenerics", "^(row|col)", archive)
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


def check_pcatools(rscript, archive=None):
    version, names = exports(rscript, "PCAtools", "^[A-Za-z]", archive)
    guide = (GUIDE / "pcatools.md").read_text(encoding="utf-8")
    table = guide.split("| R の公開名 |", 1)[1].split("\n\n", 1)[0]
    pairs = re.findall(r"^\| `(\w+)` \| `(\w+)` \|", table, re.MULTILINE)
    modules = (STD / "bioc/pcatools.yu", STD / "mark/pcatools.yu")
    if version == "2.22.4":
        pairs = [(r, yu) for r, yu in pairs if r not in ("GeomEncircle", "geom_encircle")]
    kinds = {
        name: bool(kind)
        for source in modules
        for kind, name in re.findall(
            r"^pub (?!role )(struct )?(\w+)", source.read_text(encoding="utf-8"), re.MULTILINE
        )
    }
    compare("PCAtools", version, names, pairs, kinds.keys())
    for r, yu in pairs:
        if kinds[yu] != (r == "GeomEncircle"):
            raise AssertionError(f"mismatched function or layer: {r} -> {yu}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--sources", nargs=2, metavar=("MATRIX_TAR_GZ", "PCA_TAR_GZ"),
                        help="read explicit exports from the two Bioconductor source packages")
    args = parser.parse_args()
    matrix, pca = args.sources or (None, None)
    check_matrix_generics(args.rscript, matrix)
    check_pcatools(args.rscript, pca)


if __name__ == "__main__":
    main()
