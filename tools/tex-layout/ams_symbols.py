#!/usr/bin/env python3
"""Make an optional Unicode CFF companion for TeX symbols and text indices.

This script uses the distribution fonts, never fonts supplied by the
manuscript. The font is renamed and the source
copyright and Open Font License are kept in the output directory.
"""
import argparse
import gzip
from pathlib import Path
import subprocess

GLYPHS = {
    "▶": "trianglerightsld", "◀": "triangleleftsld",
    "▲": "trianglesolid", "▼": "triangledownsld",
    "■": "squaresolid", "□": "square", "◆": "diamondsolid", "◇": "diamond",
}


def license_text(font, explicit=None):
    if explicit:
        if explicit.suffix == ".gz":
            return gzip.decompress(explicit.read_bytes()).decode("utf-8")
        return explicit.read_text(encoding="utf-8")
    for root in font.parents:
        if root.name == "texmf-dist":
            for name in ("OFL.txt", "OFL.txt.gz"):
                path = root / "doc/fonts/amsfonts" / name
                if path.is_file():
                    if name.endswith(".gz"):
                        return gzip.decompress(path.read_bytes()).decode("utf-8")
                    return path.read_text(encoding="utf-8")
    raise FileNotFoundError("install the amsfonts documentation or pass --license")


def add_subscripts(directory, mapping, outlines, metrics):
    """Complete the text subscript alphabet at the size of the existing x."""
    from fontTools.pens.boundsPen import BoundsPen
    from fontTools.pens.t2CharStringPen import T2CharStringPen
    from fontTools.pens.transformPen import TransformPen
    from fontTools.ttLib import TTFont

    license = (directory / "Liberation-LICENSE.txt").read_text(encoding="utf-8")
    if "SIL-OFL-1.1" not in license:
        raise ValueError("expected the Liberation Fonts Open Font License")
    with TTFont(directory / "LiberationSans-Regular.ttf") as source:
        cmap = source.getBestCmap()
        glyphs = source.getGlyphSet()
        unit = 1000 / source["head"].unitsPerEm
        x, small = [source["glyf"][cmap[ord(c)]] for c in "xₓ"]
        scale = (small.yMax - small.yMin) / (x.yMax - x.yMin) * unit
        shift = small.yMin * unit - x.yMin * scale
        for index, letter in zip("ₕⱼₖₗₘₙₚₛₜ", "hjklmnpst"):
            name = f"uni{ord(index):04X}"
            mapping[ord(index)] = name
            glyph = glyphs[cmap[ord(letter)]]
            advance = round(glyph.width * scale)
            pen = T2CharStringPen(advance, glyphs)
            bounds = BoundsPen(glyphs)
            for target in (pen, bounds):
                glyph.draw(TransformPen(target, (scale, 0, 0, scale, 0, shift)))
            metrics[name] = (advance, round(bounds.bounds[0]))
            outlines[name] = pen.getCharString()
    return license


def math_faces(directory):
    """Private addresses identify the original Type 1 encoding slots."""
    for design, points in enumerate((5, 6, 7, 8, 9, 10, 12)):
        for face, family in enumerate(("cmr", "cmmi", "cmsy")):
            if family == "cmsy" and points == 12:
                # LaTeX uses cmsy10 scaled up at 12 pt.
                continue
            yield directory / f"{family}{points}.pfb", 0xF0000 + 512 * design + 128 * face
    # Keep the TeX origin near the top of each delimiter or integral.
    # Minimal AMSFonts installations may lack the smaller OMX designs.
    yield directory / "cmex10.pfb", 0xF1000
    for points in (9, 8, 7):
        font = directory.parent / "cmextra" / f"cmex{points}.pfb"
        if font.is_file():
            yield font, 0xF1000 + 128 * (10 - points)
    # Reserve each design and family even when a partial AMSFonts
    # installation lacks the corresponding symbol or Fraktur face.
    for design, points in enumerate((5, 7, 10)):
        for face, family in enumerate(("msam", "msbm", "eufm")):
            folder = "euler" if family == "eufm" else "symbols"
            font = directory.parent / folder / f"{family}{points}.pfb"
            if font.is_file():
                yield font, 0xF1200 + 512 * design + 128 * face


def add_math(directory, mapping, outlines, metrics):
    """Keep TeX math designs out of the ordinary alphabet.

    Only the renderer uses these addresses. PDF text retains the original Unicode.
    """
    from fontTools.pens.boundsPen import BoundsPen
    from fontTools.pens.t2CharStringPen import T2CharStringPen
    from fontTools.t1Lib import T1Font

    ascent = 850
    for path, base in math_faces(directory):
        font = T1Font(str(path))
        glyphs = font.getGlyphSet()
        for slot, source in enumerate(font["Encoding"][:128]):
            if source == ".notdef":
                continue
            glyph = glyphs[source]
            bounds = BoundsPen(glyphs)
            glyph.draw(bounds)
            if not bounds.bounds:
                continue
            ascent = max(ascent, bounds.bounds[3])
            advance = round(glyph.width)
            pen = T2CharStringPen(advance, glyphs)
            glyph.draw(pen)
            address = base + slot
            name = f"u{address:X}"
            mapping[address] = name
            metrics[name] = (advance, round(bounds.bounds[0]))
            # Specialization can turn a shallow cubic into a line
            # (notably on small OML capitals). Preserve the source path.
            outlines[name] = pen.getCharString(optimize=False)
    return ascent


def build(out, license_file=None, font=None, subscripts=False, math=False):
    from fontTools.fontBuilder import FontBuilder
    from fontTools.pens.boundsPen import BoundsPen
    from fontTools.pens.t2CharStringPen import T2CharStringPen
    from fontTools.t1Lib import T1Font

    if not font:
        filename = subprocess.check_output(["kpsewhich", "msam10.pfb"], text=True).strip()
        if not filename:
            raise FileNotFoundError("msam10.pfb")
        font = Path(filename)
    license = license_text(font, license_file)
    if "American Mathematical Society" not in license or "OPEN FONT LICENSE" not in license:
        raise ValueError("expected the AMS Fonts Open Font License")
    glyphs = T1Font(str(font)).getGlyphSet()
    mapping = {ord(c): name for c, name in GLYPHS.items()}
    names = [".notdef", *mapping.values()]
    builder = FontBuilder(1000, isTTF=False)
    metrics = {}
    outlines = {}
    for name in names:
        glyph = glyphs[name]
        bounds = BoundsPen(glyphs)
        glyph.draw(bounds)
        advance = round(glyph.width)
        pen = T2CharStringPen(advance, glyphs)
        glyph.draw(pen)
        metrics[name] = (advance, round(bounds.bounds[0]) if bounds.bounds else 0)
        outlines[name] = pen.getCharString()
    if subscripts:
        notice = add_subscripts(out, mapping, outlines, metrics)
        license += "\n\nAdditional subscript letters derived from Liberation Sans Regular.\n" + notice
    ascent = 850
    if math:
        ascent = add_math(font.parent.parent / "cm", mapping, outlines, metrics)
    builder.setupGlyphOrder(list(outlines))
    builder.setupCharacterMap(mapping)
    family = "Fuzukue Symbols"
    ps_name = "FuzukueSymbols-Regular"
    builder.setupCFF(ps_name, {"FullName": family, "FamilyName": family, "Weight": "Regular"},
                     outlines, {})
    builder.setupHorizontalMetrics(metrics)
    builder.setupHorizontalHeader(ascent=850, descent=-250)
    version = "1.004" if math else "1.001"
    builder.setupNameTable({
        "familyName": family, "styleName": "Regular", "psName": ps_name,
        "fullName": family, "uniqueFontIdentifier": version + ";" + ps_name, "version": "Version " + version,
        "copyright": license.splitlines()[0], "licenseDescription": license,
    })
    # Small AMS symbols can rise above 850. The deepest CMEX10 glyphs
    # descend 2960 units below the baseline.
    # Keep the typographic line metrics unchanged.
    builder.setupOS2(sTypoAscender=850, sTypoDescender=-250,
                     usWinAscent=ascent, usWinDescent=2960 if math else 250, fsType=0)
    builder.setupPost()
    builder.font.recalcTimestamp = False
    builder.font["head"].created = builder.font["head"].modified = 3849984000
    out.mkdir(exist_ok=True, parents=True)
    (out / "FuzukueSymbols-OFL.txt").write_text(license, encoding="utf-8")
    builder.save(out / (ps_name + ".otf"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--license", type=Path)
    parser.add_argument("--font", type=Path, help="TeX Live msam10.pfb")
    parser.add_argument("--subscripts", action="store_true",
                        help="use the bundled Liberation Sans regular font and license in directory")
    parser.add_argument("--math", action="store_true",
                        help="include AMSFonts cm and available cmextra, symbols and euler designs")
    options = parser.parse_args()
    build(options.directory, options.license, options.font, options.subscripts, options.math)
