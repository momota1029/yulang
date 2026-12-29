#!/usr/bin/env python3
"""Check Bioconductor examples and exports with the bundled CLI alone."""

import argparse
import re
import subprocess
from pathlib import Path

GUIDE = Path("examples/bioc")
MARK = Path("examples/yumark_statistics/pcatools.yu")
STD = Path("lib/std")
MODULES = [STD / "bioc.yu", *sorted((STD / "bioc").glob("*.yu")),
           STD / "mark/pcatools.yu", STD / "mark/clusters.yu", STD / "mark/manifold.yu"]


def programs(guide, expected_by_name):
    imports, values, types = [], [], []
    for source in MODULES:
        path = source.relative_to(STD).with_suffix("")
        imports.append("use std::" + "::".join(path.parts) + "::*")
        for kind, name in re.findall(
            r"^pub (?:(struct|role) )?(\w+)", source.read_text(encoding="utf-8"), re.MULTILINE
        ):
            (types if kind else values).append(name)
    missing = [name for name in values + types if not re.search(rf"\b{name}\b", guide)]
    if missing or len(set(values)) != len(values):
        raise AssertionError(f"check duplicate or undocumented names: {missing}")
    probe = imports + [f"my exported_{v} = {v}" for v in values]
    probe += ["say: exported_row_means [[2.0,4.0],[5.0,7.0]]"]
    yield "public_api", "\n".join(probe) + "\n", "[3.0, 6.0]\n"
    print(f"{len(values)} functions and {len(types)} types/roles from {len(MODULES)} modules")
    examples = r"```(?:yuami|yulang)\n(.*?)```(?:\s*```text\n(.*?)```)?"
    for i, (src, expected) in enumerate(re.findall(examples, guide, re.DOTALL)):
        yield f"guide_{i:02}", src, expected or None
    for path in sorted(GUIDE.glob("*.yu")):
        source = path.read_text(encoding="utf-8")
        yield "example_" + path.stem, source, expected_by_name.pop(path.name, None)

    # Playground runs the same Yuami drawing code as the CLI. The host
    # PDF and HTML writers are exercised separately by check_figures.py.
    for label, article, figures, extra in [
        ("figures", MARK, ["scree", "scatter", "loading", "pairs", "tiles", "outline"],
         "my outline = fit.biplot_encircled 1 0 1 3\n"),
        ("group_figures", MARK.with_name("pcatools_groups.yu"),
         ["scree", "scores", "pairs", "tiles"], "say keep\n"),
        ("profile_figures", MARK.with_name("pcatools_profile.yu"),
         ["plane12", "plane13", "signed", "shares"], ""),
        ("cluster_figures", MARK.with_name("pcatools_clusters.yu"),
         ["map1", "quality", "map2", "flow"], ""),
        ("matrix_figures", MARK.with_name("clustered_matrix.yu"), ["dendro", "heat"], ""),
        ("som_figures", MARK.with_name("som.yu"), ["overview", "changes"], ""),
        ("ordination_figures", MARK.with_name("ordination.yu"), ["map", "comparison"], ""),
        ("landmark_figures", MARK.with_name("landmarks.yu"), ["map", "errors"], ""),
        ("gap_figures", MARK.with_name("gap.yu"), ["reference", "original_plot", "rotated_plot"], ""),
        ("neighborhood_figures", MARK.with_name("neighborhoods.yu"), ["maps", "table"], ""),
        ("isomap_figures", MARK.with_name("isomap.yu"), ["profiles", "detail"], ""),
        ("embedding_figures", MARK.with_name("embeddings.yu"), ["maps", "scores"], ""),
        ("procrustes_figures", MARK.with_name("procrustes.yu"), ["raw", "comparison"], ""),
    ]:
        setup, writer, _ = article.read_text(encoding="utf-8").partition("write_japanese(")
        if not writer:
            raise AssertionError(f"missing YuMark article in {article}")
        src = setup + extra
        for field in ("width", "height", "contents.len"):
            src += "say [" + ",".join(f"{name}.{field}" for name in figures) + "]\n"
        yield label, src, None


def checks():
    # A linked example can put its expected output in the guide without
    # repeating the source file in a second code block.
    guide = "\n".join(f.read_text(encoding="utf-8") for f in sorted(GUIDE.glob("*.md")))
    outputs = r"\[実行結果\]\(((?:files/)?[\w-]+\.yu)\)\n\n```text\n(.*?)```"
    expected_by_name = dict(re.findall(outputs, guide, re.DOTALL))
    if len(expected_by_name) != guide.count("[実行結果]("):
        raise AssertionError("missing or duplicate example output")
    for name, src, expected in programs(guide, expected_by_name):
        yield name, src, expected, True
    # Local paths require the native CLI. Keep them out of Wasm replay.
    files = (GUIDE / "files.md").read_text(encoding="utf-8")
    for i, src in enumerate(re.findall(r"```yu\n(.*?)```", files, re.DOTALL)):
        yield f"native_guide_{i:02}", src, None, False
    for path in sorted((GUIDE / "files").glob("*.yu")):
        expected = expected_by_name.pop(path.relative_to(GUIDE).as_posix(), None)
        yield "native_" + path.stem, path.read_text(encoding="utf-8"), expected, False
    if expected_by_name:
        raise AssertionError(f"missing example files: {list(expected_by_name)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--write-yu", type=Path, help="save inputs for Wasm replay")
    args = parser.parse_args()
    if args.write_yu:
        args.write_yu.mkdir(parents=True, exist_ok=True)
    for name, src, expected, portable in checks():
        if args.write_yu and portable:
            (args.write_yu / f"{name}.yu").write_text(src, encoding="utf-8")
        result = subprocess.run(
            [args.cli.resolve(), "run"],
            input=src,
            text=True,
            capture_output=True,
            timeout=120,
            check=False,
        )
        if result.returncode or not result.stdout or (expected and result.stdout != expected):
            raise AssertionError(f"{name}\n{result.stderr}\n{result.stdout[:300]}")
        print(name, "passed")


if __name__ == "__main__":
    main()
