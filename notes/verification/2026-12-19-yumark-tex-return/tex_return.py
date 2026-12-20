#!/usr/bin/env python3
"""Derive manuscript edits from an edited LaTeX export.

tex_return.py YULANG MANUSCRIPT RETURNED.tex OUTPUT.yu
tex_return.py YULANG --check [UNPATCHED]

YULANG must be built with source-marks.patch. An edit is kept only when the
changed manuscript exports exactly the returned text at that position.
Single-file manuscripts only.
"""
import difflib
import pathlib
import re
import subprocess
import sys
import tempfile
from typing import NamedTuple

ESCAPES = {r"\textbackslash{}": "\\", r"\textasciitilde{}": "~", r"\textasciicircum{}": "^"}
ESCAPES |= {"\\" + c: c for c in "{}$%#&_"}


class Region(NamedTuple):
    literal: bool
    start: int  # bytes in the manuscript
    end: int
    left: int  # characters in the export
    right: int


class Change(NamedTuple):
    region: Region | None
    ops: list
    source: str
    result: str | None


def export(binary, manuscript):
    """Return the export without its marks, and the marked regions."""
    with tempfile.TemporaryDirectory() as work:
        source, target = pathlib.Path(work, "main.yu"), pathlib.Path(work, "main.tex")
        source.write_bytes(manuscript)
        run = subprocess.run([binary, source, "-o", target], capture_output=True, text=True)
        if run.returncode:
            return None, run.stderr
        marked = target.read_text("utf-8")
    text, regions, site = "", [], None
    for part in re.split("(\ue000[^\ue001]*\ue001|\ue002)", marked):
        if part.startswith("\ue000"):
            start, end = part[2:-1].split(":")
            site = part[1] == "L", int(start), int(end), len(text)
        elif part == "\ue002":
            regions.append(Region(*site, len(text)))
        else:
            text += part
    return text, regions


def plain(tex):
    """Undo text escaping. None when a command or bare delimiter remains."""
    out, at = "", 0
    while at < len(tex):
        for spelling, char in ESCAPES.items():
            if tex.startswith(spelling, at):
                out += char
                at += len(spelling)
                break
        else:
            if tex[at] in "\\{}$%#&_~^":
                return None
            out += tex[at]
            at += 1
    return out


def opcodes(old, new):
    ops = difflib.SequenceMatcher(None, old, new, False).get_opcodes()
    return [op[1:] for op in ops if op[0] != "equal"]


def edit_literal(source, old, new):
    """Keep source newlines and escapes outside the changed characters."""
    old, new = plain(old), plain(new)
    pieces = re.findall(r"\\\$|\r\n|.", source, re.S)
    shown = [{r"\$": "$", "\r\n": " ", "\n": " "}.get(p, p) for p in pieces]
    if old is None or new is None or "".join(shown) != old:
        return None
    for a, b, c, d in reversed(opcodes(old, new)):
        pieces[a:b] = [new[c:d].replace("$", r"\$")]
    return "".join(pieces)


def edit_embedding(source, old, new):
    """Replace a spelling that occurs once. The caller checks the result."""
    whole = plain(old), plain(new)
    if None not in whole and whole[0] and source.count(whole[0]) == 1:
        return source.replace(*whole)
    ops = opcodes(old, new)
    if len(ops) == 1:
        a, b, c, d = ops[0]
        if a < b and source.count(old[a:b]) == 1:
            return source.replace(old[a:b], new[c:d])
    return None


def owner(regions, a, b):
    """A change must lie inside one region. Text wins at a shared edge."""
    inside = [r for r in regions if r.left <= a and b <= r.right]
    return max(inside, key=lambda r: (r.literal, r.right == a), default=None)


def place(regions, sent, returned, op):
    """Slide an insertion or deletion over equal text into a region."""
    a, b, c, d = op
    while owner(regions, a, b) is None:
        last = returned[d - 1] if a == b else sent[b - 1]
        if a < b and c < d or a == 0 or sent[a - 1] != last:
            return None, op
        a, b, c, d = a - 1, b - 1, c - 1, d - 1
    return owner(regions, a, b), (a, b, c, d)


def apply_ops(old, new, ops, left=0, right=None):
    out, at = "", left
    for a, b, c, d in ops:
        out += old[at:a] + new[c:d]
        at = b
    return out + old[at:right]


def restore(binary, manuscript, returned):
    sent, regions = export(binary, manuscript)
    if sent is None:
        raise SystemExit(regions)
    groups = {}
    for op in opcodes(sent, returned):
        region, op = place(regions, sent, returned, op)
        groups.setdefault(region, []).append(op)
    kept, left = [], []
    for region, ops in groups.items():
        if region is None:
            left.append(Change(None, ops, "", None))
            continue
        source = manuscript[region.start:region.end].decode()
        old = sent[region.left:region.right]
        new = apply_ops(sent, returned, ops, region.left, region.right)
        edit = edit_literal if region.literal else edit_embedding
        change = Change(region, ops, source, edit(source, old, new))
        if change.result is not None:
            got, _ = export(binary, write(manuscript, [change]))
            if got == apply_ops(sent, returned, ops):
                kept.append(change)
                continue
        left.append(change)
    output = write(manuscript, kept)
    wanted = sorted(op for change in kept for op in change.ops)
    if export(binary, output)[0] != apply_ops(sent, returned, wanted):
        raise SystemExit("edits interact; nothing was written")
    return output, kept, left, sent


def write(manuscript, changes):
    for r, _, _, result in sorted(changes, key=lambda c: c.region.start, reverse=True):
        manuscript = manuscript[:r.start] + result.encode() + manuscript[r.end:]
    return manuscript


def report(manuscript, returned, kept, left, sent):
    for name, changes in ("edited", kept), ("by hand", left):
        for change in changes:
            line = manuscript[:change.region.start].count(b"\n") + 1 if change.region else "-"
            pairs = [(sent[a:b], returned[c:d]) for a, b, c, d in change.ops]
            print(f"{name}: line {line}: {change.source!r}: {pairs}")


# (name, text in the export, returned text, manuscript text, edited text).
# None: the change is reported and the manuscript stays as it was.
CASES = [
    ("title", "往復にする", "往復にできた", "往復にする", "往復にできた"),
    ("heading", "おわりに", "まとめ", "#:end おわりに", "#:end まとめ"),
    ("escapes", r"50\%で、A\&B社", r"45\%で、R\&D部", "50%で、A&B社", "45%で、R&D部"),
    ("source newline", "はさむ辺は この", "はさむ二辺は この", "はさむ辺は\nこの", "はさむ二辺は\nこの"),
    ("dollar", r"\$3 だった", r"\$5 だった", r"\$3 だった", r"\$5 だった"),
    ("new dollar", "板を切る", r"\$2 の板を切る", "板を切る", r"\$2 の板を切る"),
    ("list item", "糸をかける", "糸を張る", "糸をかける", "糸を張る"),
    ("footnote", "税を含む", "税を除く", "税を含む", "税を除く"),
    ("unique digit", "3^{2} + 4", "5^{2} + 4", "sqrt(3^2", "sqrt(5^2"),
    ("new paragraph", "まとめた。\n", "まとめた。\n\n次に進む。\n", "まとめた。\n", "まとめた。\n\n次に進む。\n"),
    ("new heading", "まとめた。\n", "まとめた。\n\\section{次}\n", None, None),
    ("removed paragraph", "\n\n\n以上の結果をまとめた。", "", None, None),
    ("repeated exponent", "x_{1}^{2}", "x_{1}^{3}", None, None),
    ("unknown command", "結果を", r"\emph{結果}を", None, None),
    ("formula in prose", "結果を", "$x$ を", None, None),
    ("text of a call", "生えた", "生えてきた", None, None),
    ("one of two calls", "120円", "120ドル", None, None),
    ("preamble", "a4paper", "letterpaper", None, None),
]


def check(binary, unpatched=None):
    manuscript = pathlib.Path(__file__).with_name("main.yu").read_bytes()
    sent, _ = export(binary, manuscript)
    merged_tex, merged = sent, manuscript.decode()
    failed = 0
    if unpatched:
        failed = export(unpatched, manuscript)[0] != sent
        print("FAIL" if failed else "ok  ", "marks leave the export unchanged")
    for name, old, new, before, after in CASES:
        assert sent.count(old) == 1, name
        output, kept, left, _ = restore(binary, manuscript, sent.replace(old, new))
        want = manuscript.decode()
        if before is not None:
            assert want.count(before) == 1, name
            want = want.replace(before, after)
            merged_tex, merged = merged_tex.replace(old, new), merged.replace(before, after)
        good = output.decode() == want and bool(left) == (before is None)
        failed += not good
        print("ok  " if good else "FAIL", name, "" if good else (kept, left))
    output, _, left, _ = restore(binary, manuscript, merged_tex)
    good = output.decode() == merged and not left and export(binary, output)[0] == merged_tex
    print("ok  " if good else "FAIL", "all restored edits at once")
    raise SystemExit(bool(failed or not good))


if __name__ == "__main__":
    if sys.argv[2:3] == ["--check"] and len(sys.argv) < 5:
        check(sys.argv[1], *sys.argv[3:])
    if len(sys.argv) != 5:
        raise SystemExit(__doc__)
    binary, source, tex, target = sys.argv[1:]
    if pathlib.Path(target).exists():
        raise SystemExit(f"refusing to overwrite {target}")
    manuscript, returned = pathlib.Path(source).read_bytes(), pathlib.Path(tex).read_text("utf-8")
    output, kept, left, sent = restore(binary, manuscript, returned)
    pathlib.Path(target).write_bytes(output)
    report(manuscript, returned, kept, left, sent)
