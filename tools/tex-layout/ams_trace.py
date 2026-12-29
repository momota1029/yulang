#!/usr/bin/env python3
"""Inspect line and page decisions for trusted, paired AMS sources.

Runs the two compilers in separate temporary directories. TeX's log, never
its PDF, supplies the reference dimensions, glue and break penalties.
Read the two PDFs independently for actual character positions.
"""
from collections import defaultdict
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unicodedata
import xml.etree.ElementTree as ET

PT = 72 / 72.27
DRIVER = r"""\makeatletter
\AddToHook{begindocument/end}{%
  \tracingoutput=1 \tracingpages=1 \tracingparagraphs=1
  \showboxbreadth=10000 \showboxdepth=40
  \typeout{AMSREF format=\fmtversion}
  \typeout{AMSREF class=\csname ver@amsart.cls\endcsname}%
  \@for\measure:=textwidth,textheight,headheight,headsep,topskip,baselineskip,lineskip,lineskiplimit,maxdepth,parindent,parskip,jot,abovedisplayskip,belowdisplayskip,abovedisplayshortskip,belowdisplayshortskip,footnotesep,mathsurround,pretolerance,tolerance,emergencystretch,clubpenalty,widowpenalty,brokenpenalty,linepenalty,adjdemerits,hyphenpenalty,exhyphenpenalty,interlinepenalty,predisplaypenalty,postdisplaypenalty,interdisplaylinepenalty\do{%
    \ifcsname\measure\endcsname\typeout{AMSREF \measure=\expandafter\the\csname\measure\endcsname}\fi}%
  \typeout{AMSREF insert=\the\skip\footins}%
}
\makeatother
\input{document.tex}
"""
NUMBER = r"-?\d+(?:\.\d+)?"
BOX = re.compile(rf"(\.+)\\hbox\(({NUMBER})\+({NUMBER})\)x({NUMBER})(?:, glue set (- )?({NUMBER})(fil+)?)?")
GLUE = re.compile(rf"\\glue(?:\([^)]*\))? ({NUMBER})((?: (?:plus|minus) {NUMBER}(?:fil+)?)+)?")
FLEX = re.compile(rf"(plus|minus) ({NUMBER})(fil+)?")
CUT = re.compile(rf"% t=({NUMBER})(.*?) g=({NUMBER}) b=(\*|\d+) p=(-?\d+) c=(\*|-?\d+)(#?)")
GOAL = re.compile(rf"%% goal height=({NUMBER}), max depth=({NUMBER})")
CAPS = str.maketrans("ᴀʙᴄᴅᴇꜰɢʜɪᴊᴋʟᴍɴᴏᴘꞯʀꜱᴛᴜᴠᴡʏᴢ", "abcdefghijklmnopqrstuvwyz")


def bp(value):
    return round(float(value) * PT, 6)


def glue(raw):
    spec = defaultdict(float)
    for sign, amount, order in FLEX.findall(raw):
        spec[sign + order] += float(amount)
    return spec


def box_metrics(match, children):
    """Reconstruct the line before glue was set. A fil margin is infinite."""
    _, high, deep, width, minus, ratio, order = match.groups()
    scale = -float(ratio) if minus else float(ratio or 0)
    words = []
    kerns = []
    for line in children:
        if part := GLUE.match(line):
            words.append([bp(part[1]), bp(glue(part[2] or "")["plus"]),
                          bp(glue(part[2] or "")["minus"])])
        elif part := re.match(rf"\\kern\s*({NUMBER})", line):
            kerns.append(bp(part[1]))
    skips = glue(" ".join(s for s in children if s.startswith(r"\glue")))
    flex = skips[("minus" if minus else "plus") + (order or "")]
    return dict(up=bp(high), down=bp(deep), target=bp(width),
                natural=bp(float(width) - scale * flex), ratio=scale,
                order=order or "", stretch=bp(skips["plus"]), shrink=bp(skips["minus"]),
                glues=words, kerns=kerns)


def tex_log(path):
    settings = {}
    pages, cuts, boxes, passes = [], [], [], []
    level = None
    shipping = False
    box, children, before = None, [], []
    lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    for line in lines + [""]:
        if line.startswith("AMSREF "):
            key, value = line[7:].split("=", 1)
            settings[key] = value
        elif line.startswith(("@firstpass", "@secondpass", "@emergencypass")):
            passes.append(line[1:])
        elif part := GOAL.match(line):
            cuts = []
            shipping = False
        elif part := CUT.match(line):
            total, skip, goal, badness, penalty, cost, best = part.groups()
            flex = glue(skip)
            cuts.append(dict(total=bp(total), goal=bp(goal), stretch=bp(flex["plus"]),
                             shrink=bp(flex["minus"]), fill=any("fil" in k for k in flex),
                             badness=None if badness == "*" else int(badness),
                             penalty=int(penalty), cost=None if cost == "*" else int(cost),
                             best=bool(best)))
        elif line.startswith("Completed box being shipped out"):
            # Only the final record-low score is the actual break.
            winner = next((c for c in reversed(cuts) if c["best"]), None)
            if winner:
                winner["chosen"] = True
            pages.append(dict(candidates=cuts, boxes=[]))
            boxes = pages[-1]["boxes"]
            level, before = None, []
            shipping = True
            continue
        # An underfull page can dump a complete second copy of the
        # column in the log before the next actual shipout.
        if not shipping:
            continue
        depth = len(line) - len(line.lstrip("."))
        node = line[depth:]
        if box:
            if depth == len(box[1]) + 1:
                children.append(node)
            if depth > len(box[1]):
                continue
            boxes.append(dict(**box_metrics(box, children), before=before))
            box, children, before = None, [], []
        if node.startswith(r"\glue(\topskip)"):
            level = depth
        if level is None or not depth:
            continue
        if depth < level:
            level = None
        elif depth in (level, level + 1):
            if (part := BOX.match(line)) and float(part[2]) > 0:
                box = part
            elif node.startswith((r"\glue", r"\penalty", r"\kern")):
                before.append(node)
    if not pages or not any(p["boxes"] for p in pages):
        raise ValueError("No page trace in the TeX log")
    return dict(settings=settings, pages=pages, passes=passes)


def native_log(log):
    """Join paragraph-relative glyph ordinals to the final paint positions."""
    paragraphs, chosen, rows, frames = {}, {}, [], []
    candidates, current, method, plan = [], None, None, None
    for line in log.splitlines():
        if not line.startswith(b"YUMARK_AMS "):
            continue
        item = json.loads(line[11:])
        kind = item.pop("kind")
        if kind == "paragraph":
            current = item["id"]
            paragraphs[current] = item
        if kind == "break":
            chosen[current, item["start"], item["end"]] = item
        if kind == "frame":
            frames.append(item)
            candidates, rows, plan, method = [], [], None, None
        if kind == "page-search":
            candidates, method = [], item["method"]
        if kind == "page-plan":
            # Float probes can end with a local or rejected search.
            # page-search starts a new list, so no row copy is needed.
            plan = method, candidates
        if kind == "candidate":
            if not candidates or candidates[-1][0]["first"] != item["first"]:
                candidates.append([])
            candidates[-1].append(item)
        if kind == "row":
            item["break"] = chosen.get((item["paragraph"], item["start"], item["end"]))
            rows.append(item)
    if not rows or not frames:
        raise ValueError("No native AMS trace. Build yulang with --features syntax,layout-trace "
                         "and use an amsart document.")
    if plan is not None:
        method, candidates = plan
    return dict(frame=frames[-1], paragraphs=paragraphs, method=method, candidates=candidates, rows=rows)


def run(root, *cmd, env=None):
    p = subprocess.run(cmd, cwd=root, env=env, capture_output=True, timeout=300)
    if p.returncode:
        raise ValueError(f"{cmd[0]} exited {p.returncode}\n"
                         + (p.stderr + p.stdout)[-1600:].decode(errors="replace"))
    return p


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources(recorder):
    """Identify the actual classes and packages read by the engine."""
    files = {}
    for line in recorder.read_text(encoding="utf-8", errors="replace").splitlines():
        if line.startswith("INPUT "):
            p = Path(line[6:])
            if not p.is_absolute():
                p = recorder.parent / p
            if p.suffix in {".cls", ".sty", ".def", ".fd", ".tfm", ".fmt"} and p.is_file():
                files[p] = p.name
    return [{"name": name, "sha256": digest(p)} for p, name in files.items()]


# In OT1, TeX may paint an accent, kern backwards and paint the letter
# beneath it. Join only overprinted marks. Removing all accents would
# also hide a real change to the spelling of a name.
ACCENTS = dict(zip("´\x60^¨~ˇ˘¯˚˙˝¸", "\u0301\u0300\u0302\u0308\u0303\u030c\u0306\u0304\u030a\u0307\u030b\u0327"))


def overprint(points, x, y, right, value):
    if not points or not value.isalpha():
        return value
    py, px, mark, pr = points[-1]
    if mark not in ACCENTS or abs(y - py) > .1:
        return value
    if min(right - x, pr - px) <= 0 or abs(x + right - px - pr) > .25 * min(right - x, pr - px):
        return value
    points.pop()
    return value + ACCENTS[mark]


def pdf_rows(file):
    # Keep the visible runs within one tenth of a point on the same baseline.
    xml = run(file.parent, "mutool", "draw", "-q", "-F", "stext", "-o", "-", file.name).stdout
    pages = []
    for page in ET.fromstring(xml).findall("page"):
        lines = []
        # MuPDF often expands one fi ligature to a full-width f and
        # a zero-width i at its right edge. Keep the cluster together
        # before sorting by x. The next glyph can kern over that edge.
        points = []
        for ch in page.iter("char"):
            x, y = float(ch.get("x")), float(ch.get("y"))
            quad = ch.get("quad").split()
            value = ch.get("c", "")
            if not value.strip():
                continue
            value = overprint(points, x, y, float(quad[2]), value)
            if points and quad[0] == quad[2] and abs(y-points[-1][0]) < .01 and abs(x-points[-1][3]) < .05:
                points[-1][2] += value
            else:
                points.append([y, x, value, float(quad[2])])
        for y, x, ch, _ in sorted(points, key=lambda row: row[0]):
            if not lines or y - lines[-1][0] > .1:
                lines.append((y, []))
            lines[-1][1].append((x, ch))
        visual = []
        for y, group in lines:
            positions, key = [], []
            for x, ch in sorted(group, key=lambda pair: pair[0]):
                for c in unicodedata.normalize("NFKC", ch).casefold().translate(CAPS):
                    if c.isalnum():
                        positions.append(x)
                        key.append(c)
            if key:
                visual.append(dict(y=y, x=positions[0], key="".join(key), positions=positions))
        pages.append(dict(width=float(page.get("width")), height=float(page.get("height")), lines=visual))
    return pages


def compare(reference, native, tolerance):
    """A different line end is a failure even at identical coordinates."""
    count = inside = matching = points = 0
    first, structural, maximum = None, None, 0.
    for page in range(max(len(reference), len(native))):
        if page >= min(len(reference), len(native)):
            structural = structural or dict(page=page+1, reason="missing page")
            first = first or structural
            count += len((reference if page >= len(native) else native)[page]["lines"])
            continue
        a, b = reference[page], native[page]
        if max(abs(a[k] - b[k]) for k in ("width", "height")) > tolerance:
            first = first or dict(page=page+1, reason="paper dimensions")
        for ordinal in range(max(len(a["lines"]), len(b["lines"]))):
            count += 1
            prev, new = (v["lines"][ordinal] if ordinal < len(v["lines"]) else None for v in (a, b))
            loc = dict(page=page + 1, line=ordinal + 1)
            if prev is None or new is None or prev["key"] != new["key"]:
                structural = structural or dict(**loc, reason="line content or break")
                first = first or structural
                continue
            matching += 1
            dy = new["y"] - prev["y"]
            dxs = [v-u for u, v in zip(prev["positions"], new["positions"])]
            maximum = max(maximum, abs(dy), max(map(abs, dxs)))
            for i, dx in enumerate(dxs):
                points += 1
                if max(abs(dx), abs(dy)) <= tolerance:
                    inside += 1
                elif not first:
                    first = dict(**loc, reason="position", character=i + 1, dx=dx, dy=dy)
    return dict(pages=[len(reference), len(native)], lines=count, matching=matching,
                compared=points, within=inside, maximum=maximum, first=first,
                first_break=structural, tolerance=tolerance)


def compile_pair(tex, yu, yulang, work):
    origin, draft = work / "tex", work / "yu"
    origin.mkdir()
    draft.mkdir()
    # Never make a neighbour's PDF, auxiliary files or map available
    # to the native invocation. Build both sources at the same basename.
    (origin / "driver.tex").write_text(DRIVER, encoding="utf-8")
    shutil.copyfile(tex, origin / "document.tex")
    shutil.copyfile(yu, draft / "document.yu")
    env = dict(os.environ, max_print_line="10000",
               TEXINPUTS=str(tex.parent) + os.pathsep + os.getenv("TEXINPUTS", ""))
    for _ in range(2):
        run(origin, "pdflatex", "-interaction=nonstopmode", "-halt-on-error",
            "-no-shell-escape", "-recorder", "driver.tex", env=env)
    p = run(draft, yulang, "document.yu", "-o", "document.pdf",
            env=dict(os.environ, YUMARK_TRACE_AMS="1"))
    ref = tex_log(origin / "driver.log")
    ref["inputs"] = sources(origin / "driver.fls")
    new = native_log(p.stderr)
    ref["sheets"] = pdf_rows(origin / "driver.pdf")
    new["sheets"] = pdf_rows(draft / "document.pdf")
    return ref, new


def inspect(tex, yu, yulang, tolerance):
    with tempfile.TemporaryDirectory() as tmp:
        ref, new = compile_pair(tex.resolve(), yu.resolve(), yulang, Path(tmp))
    stats = compare(ref["sheets"], new["sheets"], tolerance)
    # Stable counts and coordinates suffice to match the log with each PDF.
    # Drop normalized words and report hashes for the input files instead.
    for side in (ref, new):
        for page in side["sheets"]:
            for line in page["lines"]:
                line["characters"] = len(line.pop("key"))
    return dict(summary=stats, tex=ref, native=new, inputs=[digest(tex), digest(yu)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tex", type=Path)
    parser.add_argument("yu", type=Path)
    parser.add_argument("--out", type=Path, required=True, help="new JSON output file")
    parser.add_argument("--tolerance", type=float, default=1., help="PDF points per axis")
    parser.add_argument("--check", action="store_true", help="fail on a changed page or alphanumeric line or position")
    parser.add_argument("--yulang", default=os.getenv("YULANG", "yulang"))
    args = parser.parse_args()
    if not math.isfinite(args.tolerance) or args.tolerance < 0:
        parser.error("expected a finite nonnegative tolerance")
    binary = shutil.which(args.yulang)
    if not binary:
        parser.error("cannot find yulang")
    report = inspect(args.tex, args.yu, Path(binary).resolve(), args.tolerance)
    with args.out.open("x", encoding="utf-8") as out:
        json.dump(report, out, allow_nan=False, separators=(",", ":"))
        out.write("\n")
    print(json.dumps(report["summary"], allow_nan=False, indent=2))
    if args.check and report["summary"]["first"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
