#!/usr/bin/env python3
"""Regenerate the Computer Modern, AMS and newtxmath metrics used in TeX imports.

Only the TFM metrics for supported characters are read. No glyph outlines,
font programs, expansion rules, input documents or TeX execution are needed.
The mapping follows LaTeX's fontmath.ltx and the OMS/OML encodings.
"""
from functools import cache
from pathlib import Path
from string import ascii_letters, digits
import struct
import subprocess
import sys


@cache
def font_metrics(name):
    path = subprocess.check_output(["kpsewhich", name + ".tfm"], text=True).strip()
    data = Path(path).read_bytes()
    length, header, begin, end, *sizes = struct.unpack_from(">12H", data)
    # The EC distribution pads some Text Companion files to the
    # next 512-byte block. Only zero padding can follow the TFM words.
    if 4*length > len(data) or any(data[4*length:]) or begin > end or end > 255:
        raise ValueError(name)
    base = 6 + header
    table = base + end + 1 - begin
    metrics = []
    for count in sizes[:4]:
        metrics.append(struct.unpack_from(f">{count}i", data, 4*table))
        table += count
    result = {}
    kerns = {}
    # Each character with tag 1 points to a ligature/kern program.
    k_start = table + sizes[4]
    params = length - sizes[7]
    space, stretch, shrink = struct.unpack_from(">3i", data, 4 * (params + 1))
    extra = struct.unpack_from(">i", data, 4 * (params + 6))[0] if sizes[7] > 6 else 0
    for i in range(begin, end + 1):
        w, hd, italic, _ = struct.unpack_from("4B", data, 4*(base+i-begin))
        if w == 0:
            continue
        values = [m[j] for m, j in zip(metrics, (w, hd >> 4, hd & 15, italic >> 2))]
        result[i] = values
        tag, pc = struct.unpack_from("2B", data, 4 * (base+i-begin) + 2)
        if tag & 3 != 1:
            continue
        for step in range(sizes[4]):
            skip, other, op, arg = struct.unpack_from("4B", data, 4 * (table + pc))
            if step == 0 and skip > 128:
                pc = 256 * op + arg
                continue
            if skip <= 128 and op >= 128:
                offset = k_start + (op - 128) * 256 + arg
                # A shared program can repeat a pair (e.g. cmmi X/).
                # TeX takes the first match, before the shared suffix.
                kerns.setdefault((i, other), struct.unpack_from(">i", data, 4 * offset)[0])
            if skip >= 128:
                break
            pc += skip + 1
    x_height = struct.unpack_from(">i", data, 4 * (params + 4))[0] if sizes[7] > 4 else 0
    return result, kerns, (space, stretch, shrink, extra), x_height


def read_metrics(name):
    return font_metrics(name)[:3]


@cache
def tfm(name):
    result = {}
    for i, metric in read_metrics(name)[0].items():
        values = metric.copy()
        # Keep the advance with its italic correction. TeX removes the
        # correction at a subscript, leaving it for a superscript.
        values[0] += values[3]
        result[i] = [round(v*1000/(1 << 20)) for v in values]
    return result


def lookup():
    names = {}

    def add(font, symbols, start):
        names.update((c, (font, start+i)) for i, c in enumerate(symbols))

    for c in ascii_letters+digits+"+=!?:;()[]#":
        add("cmr", c, ord(c))
    add("cmr", "ΓΔΘΛΞΠΣΥΦΨΩ", 0)
    add("cmss", "𝖠𝖡𝖢𝖣𝖤𝖥𝖦𝖧𝖨𝖩𝖪𝖫𝖬𝖭𝖮𝖯𝖰𝖱𝖲𝖳𝖴𝖵𝖶𝖷𝖸𝖹", 65)
    add("cmss", "𝖺𝖻𝖼𝖽𝖾𝖿𝗀𝗁𝗂𝗃𝗄𝗅𝗆𝗇𝗈𝗉𝗊𝗋𝗌𝗍𝗎𝗏𝗐𝗑𝗒𝗓", 97)
    add("cmss", "𝟢𝟣𝟤𝟥𝟦𝟧𝟨𝟩𝟪𝟫", 48)
    add("cmmi", "𝐴𝐵𝐶𝐷𝐸𝐹𝐺𝐻𝐼𝐽𝐾𝐿𝑀𝑁𝑂𝑃𝑄𝑅𝑆𝑇𝑈𝑉𝑊𝑋𝑌𝑍", 65)
    add("cmmi", "𝑎𝑏𝑐𝑑𝑒𝑓𝑔ℎ𝑖𝑗𝑘𝑙𝑚𝑛𝑜𝑝𝑞𝑟𝑠𝑡𝑢𝑣𝑤𝑥𝑦𝑧", 97)
    add("cmmi", "𝛼𝛽𝛾𝛿𝜖𝜁𝜂𝜃𝜄𝜅𝜆𝜇𝜈𝜉𝜋𝜌𝜎𝜏𝜐𝜙𝜒𝜓𝜔𝜀𝜗𝜛𝜚𝜍𝜑", 11)
    add("cmmi", "𝜊", 111)
    add("cmmi", "▷◁", 46)
    add("cmmi", ".,</>⋆𝜕", 58)
    add("cmmi", "ℓ", 96)
    add("cmsy", "−⋅×∗÷⋄±∓⊕⊖⊗⊘⊙◯∘•", 0)
    add("cmsy", "≍≡⊆⊇≤≥⪯⪰∼≈⊂⊃≪≫≺≻", 16)
    add("cmsy", "←→↑↓↔↗↘≃⇐⇒⇑⇓⇔↖↙∝", 32)
    add("cmsy", "′∞∈∋△▽", 48)
    add("cmsy", "\u0338", 54)  # \not, a zero-advance relation
    add("cmsy", "∀∃¬∅ℜℑ⊤⊥", 56)
    add("cmsy", "𝒜ℬ𝒞𝒟ℰℱ𝒢ℋℐ𝒥𝒦ℒℳ𝒩𝒪𝒫𝒬ℛ𝒮𝒯𝒰𝒱𝒲𝒳𝒴𝒵", 65)
    add("cmsy", "∪∩⊎∧∨⊢⊣⌊⌋⌈⌉{}⟨⟩∣∥", 91)
    add("cmsy", "|", 106)
    add("cmsy", "‖", 107)
    add("cmsy", "∖≀√", 110)
    add("cmsy", "∇", 114)
    add("cmsy", "†‡", 121)
    # U/msa and U/msb use the AMSa and AMSb slots in amsfonts.sty and
    # amssymb.sty. The .fd files determine the designs used in scripts.
    add("msam", "⊡⊞⊠□▪", 0)
    add("msam", "◊", 6)
    add("msam", "⊟⊩", 12)
    add("msam", "↠↞⇇⇉", 16)
    add("msam", "↾⇂↿⇃", 22)
    add("msam", "⇆⇄", 28)
    add("msam", "⇝", 32)
    add("msam", "≳", 38)
    add("msam", "∴∵", 41)
    add("msam", "≲", 46)
    add("msam", "≼", 52)
    add("msam", "⩽≶", 54)
    add("msam", "≒≽", 59)
    add("msam", "⩾≷", 62)
    add("msam", "⊳⊲⊵⊴", 66)
    add("msam", "▾", 72)
    add("msam", "▼▶◀", 72)
    add("msam", "▴", 78)
    add("msam", "▲", 78)
    add("msam", "✓", 88)
    add("msam", "∡", 93)
    add("msam", "⋐⋑", 98)
    add("msam", "⌜⌝", 112)
    add("msam", "⌞⌟", 120)
    add("msam", "∁", 123)
    add("msam", "⊛", 126)
    add("msbm", "≰≱≮≯⊀⊁", 2)
    add("msbm", "⋠⋡", 14)
    add("msbm", "≁≇", 28)
    add("msbm", "⊊⊋⊈⊉∦∤", 40)
    add("msbm", "⊬", 48)
    add("msbm", "↛⇍⇏⇎", 57)
    add("msbm", "∄", 64)
    add("msbm", "ℶℷℸ", 105)
    add("msbm", "⋉⋊", 110)
    add("msbm", "ϰ", 123)
    add("msbm", "𝔸𝔹ℂ𝔻𝔼𝔽𝔾ℍ𝕀𝕁𝕂𝕃𝕄ℕ𝕆ℙℚℝ𝕊𝕋𝕌𝕍𝕎𝕏𝕐ℤ", 65)
    # Euler Fraktur. Keep the two dedicated OMS operators Re and Im.
    add("eufm", "𝔄𝔅ℭ𝔇𝔈𝔉𝔊ℌ", 65)
    add("eufm", "𝔍𝔎𝔏𝔐𝔑𝔒𝔓𝔔", 74)
    add("eufm", "𝔖𝔗𝔘𝔙𝔚𝔛𝔜ℨ", 83)
    add("eufm", "𝔞𝔟𝔠𝔡𝔢𝔣𝔤𝔥𝔦𝔧𝔨𝔩𝔪𝔫𝔬𝔭𝔮𝔯𝔰𝔱𝔲𝔳𝔴𝔵𝔶𝔷", 97)
    add("cmbx", "𝐀𝐁𝐂𝐃𝐄𝐅𝐆𝐇𝐈𝐉𝐊𝐋𝐌𝐍𝐎𝐏𝐐𝐑𝐒𝐓𝐔𝐕𝐖𝐗𝐘𝐙", 65)
    add("cmbx", "𝐚𝐛𝐜𝐝𝐞𝐟𝐠𝐡𝐢𝐣𝐤𝐥𝐦𝐧𝐨𝐩𝐪𝐫𝐬𝐭𝐮𝐯𝐰𝐱𝐲𝐳", 97)
    add("cmbx", "𝟎𝟏𝟐𝟑𝟒𝟓𝟔𝟕𝟖𝟗", 48)
    add("cmmib", "𝑨𝑩𝑪𝑫𝑬𝑭𝑮𝑯𝑰𝑱𝑲𝑳𝑴𝑵𝑶𝑷𝑸𝑹𝑺𝑻𝑼𝑽𝑾𝑿𝒀𝒁", 65)
    add("cmmib", "𝒂𝒃𝒄𝒅𝒆𝒇𝒈𝒉𝒊𝒋𝒌𝒍𝒎𝒏𝒐𝒑𝒒𝒓𝒔𝒕𝒖𝒗𝒘𝒙𝒚𝒛", 97)
    return names


# Map our OT1 cluster slots to T1. A monospaced run never converts
# ASCII quotes, dashes or backslashes into typographic punctuation.
EC = {11: 27, 12: 28, 13: 29, 14: 30, 15: 31, 34: 17, 92: 16, 123: 21, 124: 22}


@cache
def _latin_modern(name):
    chars, kerns, spaces = read_metrics(name)
    codes = [*range(11, 16), *range(32, 127)]
    slots = {n: n if name.startswith("ec-lmtt") else EC.get(n, n) for n in codes}
    glyphs = {i: chars[n] for i, n in slots.items() if n in chars}
    # Slot 32 is the T1 visible-space glyph. Word spaces are glue.
    pairs = {(a, b): kerns[x, y] for a, x in slots.items() for b, y in slots.items()
             if a != 32 and b != 32 and (x, y) in kerns}
    return glyphs, pairs, spaces


def text_faces(lmodern):
    # Match ROMAN + JAPANESE + ITALIC + MONO + small optical designs. Zero entries use
    # OpenType metrics. Ligature clusters are measured once as a unit.
    names = [
        "cmr10", "cmbx10", "cmr8", "cmcsc10", "cmr7",
        "cmssbx10", "cmss12", "cmss9", "cmss10", "cmss17",
        "cmr12", "cmr9", "cmss8", "cmbx12", "cmr17",
        "cmti7", "cmti8", "cmti9", "cmti10", "cmti12",
        "cmtt8", "cmtt9", "cmtt10", "cmtt12",
        "cmr5", "cmr6", "cmbx8", "cmbx9", "cmbx7",
    ]
    if lmodern:
        names = ["ec-lm" + name[2:].replace("ti", "ri") for name in names]
    return names


def extended_text():
    """T1 letters and the OT1/T1 glyphs used to compose text accents.

    Each metric is a vector in the same face order as generate_text.
    Share identical vectors. Two left (or right) glyphs share a kerning
    class only if every pair agrees in all designs, including zeroes.
    """
    names = text_faces(True)
    letters = ("ĂĄĆČĎĚĘĞĹĽŁŃŇŊŐŔŘŚŠŞŤŢŰŮŸŹŽŻĲİđ§"
               "ăąćčďěęğĺľłńňŋőŕřśšşťţűůÿźžżĳ¡¿£"
               "ÀÁÂÃÄÅÆÇÈÉÊËÌÍÎÏÐÑÒÓÔÕÖŒØÙÚÛÜÝÞẞ"
               "àáâãäåæçèéêëìíîïðñòóôõöœøùúûüýþß")
    assert len(letters) == 128
    vectors = {}

    def index(values):
        return vectors.setdefault(tuple(values), len(vectors))

    def word(seq):
        return "[" + ",".join(map(str, seq)) + "]"

    def dimensions(faces, code):
        glyphs = [read_metrics(name)[0].get(code, (0, 0, 0, 0)) for name in faces]
        return [index(v) for v in zip(*glyphs)]

    def matrix(name, rows, kind="u16"):
        yield "#[rustfmt::skip]"
        yield f"pub(super) const {name}: &[[{kind};{len(rows[0])}]] = &["
        for row in rows:
            yield f"    {word(row)},"
        yield "];"

    yield "// Generated by tools/tex-layout/metrics.py. TFM fix_words, units of 2^-20 em."
    yield "// Each index selects one row of VALUES, in the face order of widths.rs."
    yield "#[rustfmt::skip]"
    yield "pub(super) fn slot(c: char) -> Option<u8> {"
    yield "    Some(match c {"
    for i in range(0, 128, 8):
        yield "        " + " ".join(f"'{letters[x]}'=>{128+x}," for x in range(i, i+8))
    yield "        'Đ'=>208, _=>return None,"
    yield "    })"
    yield "}"
    yield from matrix("T1", [dimensions(names, i) for i in range(128, 256)])
    # Match the accent and dotless-letter commands in ot1enc.def and t1enc.def.
    for modern, marks in [(False, [18, 19, 94, 126, 127, 125, 23, 20, 21, 22, 95, 24, 16, 17]),
                          (True, [*range(12), 25, 26])]:
        faces = text_faces(modern)
        rows = [dimensions(faces, i) for i in marks]
        xh = index(font_metrics(name)[3] for name in faces)
        label = "T1" if modern else "OT1"
        yield f"pub(super) const {label}_X_HEIGHT: usize = {xh};"
        yield from matrix(label + "_MARKS", rows)
    yield from matrix("OT1", [dimensions(text_faces(False), i) for i in range(25, 32)])

    # Store the T1 pairs involving an extended character separately.
    # Use the same logical ASCII and ligature codes as lmodern.rs.
    codes = [*range(11, 16), *range(33, 127), *range(128, 256)]
    pairs = {}
    zero = index([0] * len(names))
    for face, name in enumerate(names):
        slots = {n if name.startswith("ec-lmtt") else EC.get(n, n): n for n in codes}
        for (raw_a, raw_b), amount in read_metrics(name)[1].items():
            if max(raw_a, raw_b) < 128 or not amount or raw_a not in slots or raw_b not in slots:
                continue
            key = slots[raw_a], slots[raw_b]
            pairs.setdefault(key, [0] * len(names))[face] = amount
    pairs = {key: index(row) for key, row in sorted(pairs.items())}

    def classes(right):
        programs = {}
        for i in range(256):
            program = tuple(pairs.get((j, i) if right else (i, j), zero) for j in codes)
            yield programs.setdefault(program, len(programs))

    left, right = list(classes(False)), list(classes(True))
    yield from matrix("CLASSES", [left, right], "u8")
    table = [[zero] * (max(right)+1) for _ in range(max(left)+1)]
    for (a, b), value in pairs.items():
        table[left[a]][right[b]] = value
    assert all(table[left[a]][right[b]] == pairs.get((a, b), zero) for a in codes for b in codes)
    yield from matrix("KERN", table)
    # TS1 slot 167 accompanies the OT1 designs. A 14.4pt section
    # selects tcss1440 even though the OT1 heading scales cmss12.
    def companion(name):
        families = {"r": "rm", "bx": "bx", "csc": "rm", "ssbx": "sx",
                    "ss": "ss", "ti": "ti", "tt": "tt"}
        family = name[2:].rstrip(digits)
        size = int(name[2 + len(family):])
        return "tc" + families[family] + f"{1728 if size == 17 else size * 100:04d}"

    tc = [companion(n) for n in text_faces(False)]
    yield from matrix("SECTION", [dimensions(tc, 167)])
    # TS1 has stacked fractions for CM, diagonal fractions for Latin Modern.
    ts1 = [name.replace("ec-", "ts1-") for name in names]
    for key, faces in (("FRACTIONS", tc), ("FRACTIONS_LM", ts1)):
        yield from matrix(key, [dimensions(faces, slot) for slot in (188, 189, 190)])
    yield f"pub(super) const SECTION_LARGE: [i32; 4] = {read_metrics('tcss1440')[0][167]};"
    yield from matrix("VALUES", list(vectors), "i32")


def generate_text(lmodern=False):
    names = text_faces(lmodern)
    load = _latin_modern if lmodern else read_metrics
    yield "// Generated by tools/tex-layout/metrics.py. TFM fix_words, units of 2^-20 em."
    yield "// The first five codes in each row are ff, fi, fl, ffi and ffl."
    yield "#[rustfmt::skip]"
    yield "pub(super) const LATIN: &[[[i32;3]; 100]] = &["
    codes = [*range(11, 16), *range(32, 127)]
    pairs = {}
    for face, name in enumerate(names, 2):
        glyphs, kerns, spaces = load(name)
        glyphs[32] = [spaces[0], 0, 0, 0]
        yield f"    [ // {name}"
        for i in range(0, len(codes), 4):
            row = [glyphs.get(c, [0, 0, 0])[:3] for c in codes[i:i+4]]
            yield "        " + ", ".join(str(x).replace(" ", "") for x in row) + ","
        yield "    ],"
        for (a, b), amount in sorted(kerns.items()):
            # Slot 32 is replaced by word glue above. Its OT1 stroke
            # kern for constructing Ł must not tighten a space before L.
            if a in codes and b in codes and amount and 32 not in (a, b):
                pairs.setdefault(amount, []).append(f"({face},{a},{b})")
    yield "];"
    yield "#[rustfmt::skip]"
    yield "pub(super) const SPACE: &[[i32;3]] = &["
    for name in names:
        _, stretch, shrink, extra = load(name)[2]
        yield f"    [{stretch},{shrink},{extra}], // {name}"
    yield "];"
    yield "#[rustfmt::skip]"
    yield "pub(super) const CORRECTION: &[[i32;100]] = &["
    # \textup also asks TeX for the preceding glyph's italic correction
    # when the theorem name is in an upright bold face.
    for name in names:
        glyphs = load(name)[0]
        yield f"    [ // {name}"
        for i in range(0, len(codes), 10):
            row = [glyphs.get(c, [0]*4)[3] for c in codes[i:i+10]]
            yield "        " + ", ".join(str(x) for x in row) + ","
        yield "    ],"
    yield "];"
    yield "#[rustfmt::skip]"
    yield "pub(super) fn kern(face:usize,left:u8,right:u8)->i32{"
    yield "    match (face,left,right) {"
    for delta, keys in sorted(pairs.items()):
        for i in range(0, len(keys), 6):
            line = " | ".join(keys[i:i+6])
            yield "        " + line + (" |" if i+6 < len(keys) else f" => {delta},")
    yield "        _=>0,"
    yield "    }"
    yield "}"


def negated_relations(lmodern):
    # fontmath.ltx: \neq is a zero-width \not followed by =. For
    # \notin the slash is on the first row of \ooalign, the membership
    # sign on the last. Its depth, not the slash's, is the box depth.
    not_equal, not_in = [], []
    roman, italic, symbols = ("rm-lmr", "lmmi", "lmsy") if lmodern else ("cmr", "cmmi", "cmsy")
    for n in (5, 6, 7, 8, 9, 10, 12):
        bank = tfm(symbols + str(min(n, 10)))
        eq = tfm(roman + str(n))[ord("=")]
        mark = bank[0x36]
        not_equal.append([eq[0], max(mark[1], eq[1]), max(mark[2], eq[2]), 0])
        slash = tfm(italic + str(n))[0x3D]
        element = bank[0x32]
        not_in.append([element[0], slash[1], element[2], 0])
    return {"≠": not_equal, "∉": not_in}


def generate_stock_sans():
    yield "// Generated by tools/tex-layout/metrics.py from the OT1 cmss, cmssi and cmssbx TFM files."
    yield "// Width (without correction), height, depth, italic correction in 1/1000 em."
    yield "// ot1cmss.fd selects the 8 pt face for every smaller design."
    sizes = (8, 9, 10, 12, 17)
    ligatures = [(s, n) for n, s in enumerate(("ff", "fi", "fl", "ffi", "ffl"), 11)]
    upright = [(c, index) for c, (face, index) in lookup().items() if face == "cmr"]
    slanted = [(c, ord(c)) for c in ascii_letters]
    for name, font, chars in [("UPRIGHT", "cmss", upright), ("SLANTED", "cmssi", slanted)]:
        yield "#[rustfmt::skip]"
        yield f"pub(super) const {name}: &[(&str, [[i32; 4]; 5])] = &["
        faces = [read_metrics(font + str(n))[0] for n in sizes]
        for c, index in sorted(chars + ligatures):
            rows = [[round(x*1000/(1 << 20)) for x in face[index]] for face in faces]
            yield f'    ("{c}", {rows}),'
        yield "];"
    yield "#[rustfmt::skip]"
    yield "pub(super) const BOLD: &[(&str, [i32; 4])] = &["
    bold = read_metrics("cmssbx10")[0]
    for c, index in sorted([(c, ord(c)) for c in ascii_letters + digits] + ligatures):
        row = [round(x*1000/(1 << 20)) for x in bold[index]]
        yield f'    ("{c}", {row}),'
    yield "];"


def optical_slots():
    """Family and encoding slot in the TeX companion, before choosing a design."""
    yield "// Optical glyphs in the optional TeX companion, by encoding and slot."
    yield "#[rustfmt::skip]"
    yield "pub(super) fn optical_slot(c: char) -> Option<u32> {"
    yield "    Some(match c {"
    for i, family in enumerate(("cmr", "cmmi", "cmsy", "msam", "msbm", "eufm")):
        slots = sorted((ord(c), slot) for c, (font, slot) in lookup().items() if font == family)
        while slots:
            a, start = slots.pop(0)
            b = a
            while slots and slots[0] == (b + 1, start + (b - a) + 1):
                b = slots.pop(0)[0]
            offset = 128 * i + start
            if a == b:
                yield f"        '{chr(a)}' => {offset},"
            else:
                yield f"        '{chr(a)}'..='{chr(b)}' => {offset} + c as u32 - '{chr(a)}' as u32,"
    yield "        _ => return None,"
    yield "    })"
    yield "}"
    yield ""


def generate():
    yield "// Generated by tools/tex-layout/metrics.py from TeX Live TFM files."
    yield "// Advance, height, depth and italic correction in thousandths of an em."
    yield "// At 5, 6, 7, 8, 9, 10 and 12 pt, following the LaTeX font definitions."
    yield "// AMS symbols and Euler Fraktur select designs 5, 7 and 10 only."
    roman = "".join(sorted(c for c, (face, _) in lookup().items() if face == "cmr"))
    yield "pub(super) const ROMAN: &str ="
    yield f'    "{roman}";'
    yield ""
    yield from optical_slots()
    yield "#[rustfmt::skip]"
    # Both empty sets have U+2205. AMSb slot 63 is the wide round form.
    alt = [tfm("msbm"+str(n))[63] for n in (5, 7, 7, 10, 10, 10, 10)]
    yield f"pub(super) const VARNOTHING: [[i32; 4]; 7] = {alt};"
    yield "#[rustfmt::skip]"
    yield "pub(super) fn dimensions(c: char) -> Option<[[i32; 4]; 7]> {"
    yield "    Some(match c {"
    latin = []
    widths = {}
    edges = {}
    skews = {}
    corrections = {}

    def advances(ch, font, index, sizes):
        metrics = [read_metrics(font + str(n))[0][index] for n in sizes]
        advance = tuple(w + italic for w, _, _, italic in metrics)
        widths.setdefault(advance, []).append(repr(ch))
        correction = tuple(m[3] for m in metrics)
        if any(correction):
            corrections.setdefault(correction, []).append(repr(ch))

    names = lookup()
    for ch, (font, index) in sorted(names.items()):
        large = 12 if font in ("cmr", "cmmi", "cmbx") else 10
        # umsa.fd, umsb.fd and ueuf.fd use <-6>, <6-8> and <8-> even when
        # a matching optical font file is installed.
        sizes = (5, 7, 7, 10, 10, 10, 10) if font in ("msam", "msbm", "eufm") else (
            5, 6, 7, 8, 9, 10, large)
        if font == "cmss":
            # Both ot1cmss.fd and ot1lmss.fd stop at the 8 pt design.
            sizes = (8, 8, 8, 8, 9, 10, 12)
        records = [tfm(font+str(n))[index] for n in sizes]
        # The drawing grid is too coarse for the vertical extent of a
        # composite display. Keep both TFM edges until the final baseline.
        extents = []
        for n, (_, height, depth, _) in zip(sizes, records):
            _, h, d, _ = read_metrics(font+str(n))[0][index]
            extents.extend(round(max(0, v)*1_000_000/(1 << 20)) for v in (h, d))
            # glyph_height and fraction_edge still use the shared
            # heights for styles without the fine display metrics.
            expected = {431: 0.43056, 644: 0.644444, 694: 0.694444}.get(height)
            if expected is not None:
                assert abs(h / (1 << 20) - expected) < 0.00001, (font, n, ch)
            if depth == 194:
                assert abs(d / (1 << 20) - 0.194444) < 0.00001, (font, n, ch)
        edges.setdefault(tuple(extents), []).append(repr(ch))
        # omlcmm.fd and omscmsy.fd specify the skewchar. The kern
        # against that slot shifts an accent on a single math character.
        skew = {"cmmi": 127, "cmmib": 127, "cmsy": 48}.get(font)
        if skew is not None:
            shifts = tuple(round(read_metrics(font+str(n))[1].get((index, skew), 0)
                                 * 1_000_000 / (1 << 20)) for n in sizes)
            if any(shifts):
                skews.setdefault(shifts, []).append(repr(ch))
        advances(ch, font, index, sizes)
        yield f"        '{ch}' => {records},"
        # OT1 operators and bold OML use distinct shapes in lmodern.
        # Normal OML and OMS metrics coincide at this precision.
        name = {"cmr": "rm-lmr", "cmss": "rm-lmss", "cmbx": "rm-lmbx", "cmmib": "lmmib",
                "cmmi": "lmmi", "cmsy": "lmsy"}.get(font)
        if name:
            designs = (5, 7, 7, 10, 10, 10, 10) if font == "cmmib" else sizes
            values = [tfm(name+str(n))[index] for n in designs]
            if values != records:
                latin.append(f"        '{ch}' => {values},")
    lm_negated = negated_relations(True)
    for ch, records in negated_relations(False).items():
        yield f"        '{ch}' => {records},"
        if lm_negated[ch] != records:
            latin.append(f"        '{ch}' => {lm_negated[ch]},")
    yield "        _ => return None,"
    yield "    })"
    yield "}"
    yield ""
    yield "// Only the Latin Modern designs that differ from the default bank."
    yield "#[rustfmt::skip]"
    yield "pub(super) fn lmodern(c: char) -> Option<[[i32; 4]; 7]> {"
    yield "    Some(match c {"
    yield from latin
    yield "        _ => return None,"
    yield "    })"
    yield "}"
    yield ""
    yield "// RSFS and calligraphic capitals have distinct widths and slant."
    yield "// ursfs.fd selects rsfs5 at 5/6pt, rsfs7 at 7pt and rsfs10 above."
    yield "#[rustfmt::skip]"
    yield "pub(super) const SCRIPT: [[[i32; 4]; 26]; 3] = ["
    for name in ("rsfs10", "rsfs7", "rsfs5"):
        yield "    ["
        for index in range(65, 91):
            yield f"        {tfm(name)[index]}, // {chr(index)}"
        yield "    ],"
    yield "];"
    yield ""
    # jsclasses uses the text-style CMEX10 operators at all body sizes.
    for ch, slot in zip("∮⨀⨁⨂∑∏∫⋃⋂⨄⋀⋁∐", (72, 74, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 96)):
        if ch not in names:
            advances(ch, "cmex", slot, [10] * 7)
    yield "// Height and depth in millionths of an em for each optical design."
    yield "#[rustfmt::skip]"
    yield "pub(super) fn edges(c: char) -> Option<[i32; 14]> {"
    yield "    Some(match c {"
    for values, chars in edges.items():
        yield f"        {' | '.join(chars)} => {list(values)},"
    yield "        _ => return None,"
    yield "    })"
    yield "}"
    yield ""
    yield "// Accent skew kern in millionths of an em, by optical design."
    yield "#[rustfmt::skip]"
    yield "pub(super) fn skew(c: char) -> Option<[i32; 7]> {"
    yield "    Some(match c {"
    for values, chars in skews.items():
        yield f"        {' | '.join(chars)} => {list(values)},"
    yield "        _ => return None,"
    yield "    })"
    yield "}"
    yield ""
    yield "// Text-style math advances including italic correction, in TFM fix_words."
    yield "#[rustfmt::skip]"
    yield "pub(super) fn advances(c: char) -> Option<[i32; 7]> {"
    yield "    Some(match c {"
    for values, chars in widths.items():
        yield f"        {' | '.join(chars)} => {list(values)},"
    yield "        _ => return None,"
    yield "    })"
    yield "}"
    yield ""
    yield "// TeX removes the nucleus italic correction before a lone subscript."
    yield "#[rustfmt::skip]"
    yield "pub(super) fn italic(c: char) -> [i32; 7] {"
    yield "    match c {"
    for values, chars in corrections.items():
        yield f"        {' | '.join(chars)} => {list(values)},"
    yield "        _ => [0; 7],"
    yield "    }"
    yield "}"


def generate_newtx():
    """Numbers for the default newtxmath letters, punctuation, + and =.

    The OML and LMS optical faces switch at 6.3 and 8.6 pt. The plus
    and equals slots are declared explicitly by newtxmath.sty.
    """
    source = {ch: (font, index) for ch, (font, index) in lookup().items()
              if font == "cmmi" and (index in range(11, 40) or index in (58, 59)
                                     or 65 <= index <= 90 or 97 <= index <= 122)}
    source.update({"+": ("ntxsy", 207), "−": ("ntxsy", 0), "=": ("ntxmia", 61)})
    yield "// Generated by tools/tex-layout/metrics.py from newtxmath TFM measurements."
    yield "// Advance (including slant), height, depth, italic correction, in 1/1000 em."
    yield "// Each entry supplies the text, 7-point and 5-point designs, in that order."
    yield "#[rustfmt::skip]"
    yield "pub(super) fn dimensions(c: char) -> Option<[[i32; 4]; 3]> {"
    yield "    Some(match c {"
    for ch, (font, index) in source.items():
        if font == "cmmi":
            font = "ntxmi"
        names = [font + n for n in ("", "7", "5")] if font != "ntxmia" else [font]*3
        records = [tfm(name)[index] for name in names]
        yield f"        '{ch}' => {records},"
    yield "        _ => return None,"
    yield "    })"
    yield "}"


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2] / "crates/yu-core"
    for relative, lines in [
        ("examples/math_pdf/measure/tex_metrics.rs", generate()),
        ("examples/math_pdf/measure/newtx.rs", generate_newtx()),
        ("examples/math_pdf/texts/stock_sans.rs", generate_stock_sans()),
        ("src/typeset/pdf/mixed/latin/widths.rs", generate_text()),
        ("src/typeset/pdf/mixed/latin/lmodern.rs", generate_text(lmodern=True)),
        ("src/typeset/pdf/mixed/latin/extended/data.rs", extended_text()),
    ]:
        dest = root / relative
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text("\n".join(lines) + "\n", encoding="utf-8")
