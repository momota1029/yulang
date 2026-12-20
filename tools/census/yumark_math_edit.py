"""Compare native Yumark previews for the same 144 formulas and two small edits."""
import argparse
import json
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory
from time import perf_counter

from yumark_editor import editor


def revisions():
    header = """use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
use std::mark::ams::math::*

write_article manuscript::get()

...

# 準備

"""
    source = header + "".join(
        f"例 {i} では、$x$ と $y$ を $[0,1)$ にとる。和を $x+y$ と書くと、"
        f"その二乗は $(x+y)^2$ となる。\n\n$$ (x+y)^2 = x^2 + 2 x y + y^2 + {i} - {i} $$\n\n"
        for i in range(24)
    )
    yield source
    source = source.replace("例 12 では", "例 12 で今は")
    yield source
    yield source.replace("+ 12 - 12", "+ 13 - 12")


def trial(binary):
    output, times = [], []
    with TemporaryDirectory() as folder, editor(binary.resolve(), folder) as send:
        for rev, source in enumerate(revisions(), 1):
            start = perf_counter()
            build = send("build", rev, english=False, changes={"main.yu": source})
            assert "error" not in build, build
            view = send("view", rev, first=0, end=2, base=rev - 1 if rev > 1 else None)
            elapsed = (perf_counter() - start) * 1000
            info = json.loads(build.pop("info"))
            assert info["count"] == 2 and info["reused"] == (rev > 1), info
            assert "error" not in view and view["patch"] == (rev > 1), view.get("error")
            times.append([info.pop(k) for k in ("compile", "execute", "layout")] + [elapsed])
            output.append((build, info, view))
        output.append(send("pdf", 3))
    return output, times


def summary(values):
    return f"{median(values):.2f} ({min(values):.2f}–{max(values):.2f})"


def compare(before, after, warmed=False):
    expected = None
    samples = [[] for _ in range(2)]
    for pair in range(0 if warmed else -1, 3):
        for side in ((1, 0) if pair == 1 else (0, 1)):
            result, times = trial((before, after)[side])
            if expected is None:
                expected = result
            for item, (a, b) in enumerate(zip(expected, result, strict=True)):
                assert a == b, (pair, side, item)
            if pair >= 0:
                samples[side].append(times)
    for rev, action in enumerate(("initial", "text", "formula")):
        for key, phase in enumerate(("compile", "execute", "layout", "build + view")):
            cells = [summary([s[rev][key] for s in side]) for side in samples]
            print(action, phase, *cells, sep="\t")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--warmed", action="store_true", help="skip a separately run warm-up pair")
    compare(**vars(parser.parse_args()))
