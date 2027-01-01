#!/usr/bin/env python3
"""Collect licensed preview fonts from the Ubuntu packages in the build job."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BASE = (
    "latinmodern-math.otf", "HaranoAjiMincho-Regular.otf", "HaranoAjiGothic-Medium.otf",
    "lmroman10-regular.otf", "lmroman10-bold.otf", "lmroman8-regular.otf",
    "lmromancaps10-regular.otf", "lmroman7-regular.otf",
)
EXTRA = (HERE / "tex-fonts.txt").read_text(encoding="utf-8").splitlines()
LICENSES = {
    "STIX-LICENSE.txt": "fonts-stix",
    "IPAex-LICENSE.txt": "fonts-ipaexfont-mincho",
    "TeXGyre-LICENSE.txt": "fonts-texgyre",
    "Liberation-LICENSE.txt": "fonts-liberation",
}


def collect(root, dest):
    share = root / "usr/share"
    docs = share / "doc"
    need = set((*BASE, *EXTRA, "msam10.pfb"))
    sources = {}
    for f in share.rglob("*"):
        if f.name in need and not f.is_symlink() and f.is_file():
            if f.name in sources:
                raise ValueError(f"Multiple copies of {f.name}")
            sources[f.name] = f
    for name, package in LICENSES.items():
        sources[name] = docs / package / "copyright"
    other = docs / "fonts-ipaexfont-gothic/copyright"
    if other.read_bytes() != sources["IPAex-LICENSE.txt"].read_bytes():
        raise ValueError("Expected the combined IPAex copyright and license")
    dest.mkdir(parents=True, exist_ok=True)
    for name in (*BASE, *EXTRA):
        if not name.startswith("FuzukueSymbols-"):
            shutil.copyfile(sources[name], dest / name)
    subprocess.run([
        sys.executable, "-B", HERE.parents[1] / "tools/tex-layout/ams_symbols.py", dest,
        "--font", sources["msam10.pfb"], "--license", docs / "texlive-doc/fonts/amsfonts/OFL.txt.gz",
        "--subscripts", "--math",
    ], check=True)
    for name in (*BASE, *EXTRA):
        if not (dest / name).stat().st_size:
            raise ValueError(f"Empty font resource {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", type=Path, help="dpkg-deb -x destination")
    parser.add_argument("fonts", type=Path)
    args = parser.parse_args()
    collect(args.packages, args.fonts)
