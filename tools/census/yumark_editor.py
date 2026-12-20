"""Check the native editor's JSON lines and length-prefixed PDF replies."""
from contextlib import contextmanager
from io import BytesIO
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from threading import Timer

from pypdf import PdfReader


MAIN = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*

write_article manuscript::get()

...

\title: Survey

\embed mod chapter

\bibliography("refs.bib")
"""
CHAPTER = r"""emit manuscript::get()

...

#:shore Shore
測点 $x_1^2+1$ の記録を調べた\bib("tide")。
"""
BIB = "@misc{tide, title={Summer tides}}"


@contextmanager
def editor(binary, folder):
    fonts = Path(os.environ["YUMARK_FONTS"]).resolve()
    with subprocess.Popen([binary, "main.yu", fonts, ""], cwd=folder, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as process:
        def send(op, revision=None, **args):
            request = {"op": op, **args}
            if revision is not None:
                request["revision"] = revision
            process.stdin.write(json.dumps(request).encode() + b"\n")
            process.stdin.flush()
            line = process.stdout.readline()
            assert line.endswith(b"\n"), (op, revision, line)
            reply = json.loads(line)
            if "request_id" in args:
                assert reply["revision"] == revision and reply["request_id"] == args["request_id"], reply
            if "bytes" in reply:
                assert op == "pdf"
                data = process.stdout.read(reply["bytes"])
                assert len(data) == reply["bytes"] and data.startswith(b"%PDF-")
                return data
            return reply

        timeout = Timer(90, process.kill)
        timeout.start()
        try:
            yield send
        finally:
            process.stdin.close()
            process.wait(timeout=10)
            timeout.cancel()
        assert process.returncode == 0
        assert not process.stdout.read()


def text(pdf):
    page, = PdfReader(BytesIO(pdf)).pages
    return "".join(page.extract_text().split())


def check(send):
    def build(revision, changes, reveal=None):
        reply = send("build", revision, changes=changes, english=True, reveal=reveal)
        assert "error" not in reply, reply
        assert {"latex", "reveal"} <= set(reply["features"])
        assert json.loads(reply["info"])["count"] == 1

    def view(revision):
        reply = send("view", revision, first=0, end=1)
        assert "error" not in reply and not reply["patch"], reply.get("error")
        entries = json.loads(reply["view"])["map"]["entries"]
        runs, = reply["selection"]
        return entries, "".join(run[-1] for run in runs)

    def stale(revision):
        for op in ("latex", "pdf"):
            assert send(op, revision) == {"error": "outdated preview"}, (op, revision)

    # No source is saved to disk. All offsets refer to UTF-8 in this buffer,
    # including the Japanese text before and after the opened formula.
    build(1, {"main.yu": MAIN, "chapter.yu": CHAPTER, "refs.bib": BIB})
    pdf = send("pdf", 1)
    tex = send("latex", 1)["latex"]
    assert r"\title{Survey}" in tex and r"\cite{tide}" in tex and "Summer tides" in tex
    assert r"x_{1}^{2}" in tex and "Summertides" in text(pdf)
    raw, formula = CHAPTER.encode(), b"$x_1^2+1$"
    start = raw.index(formula)
    target = {"start": start, "end": start + len(formula)}
    entries, selected = view(1)
    assert formula.decode() not in selected
    assert any(e.get("file") == "chapter.yu" and e["kind"] == "embedding"
               and e["source"] == target for e in entries)

    build(2, {}, {"file": "chapter.yu", **target})
    opened, selected = view(2)
    spelling = [e for e in opened if e["kind"] == "spelling"]
    assert spelling and all(e["file"] == "chapter.yu" for e in spelling)
    spans = [e["source"] for e in spelling]
    assert b"".join(raw[s["start"]:s["end"]] for s in spans) == formula, spans
    assert formula.decode() in selected
    hit = send("locate", 2, file="chapter.yu", offset=start + 1)["hit"]
    assert hit["file"] == "chapter.yu" and hit["kind"] == "spelling"
    assert hit["source"] == {"start": start + 1, "end": start + 2}

    # Later text and commands keep their source offsets after substitution.
    def following(items):
        return [(e["kind"], e["source"]) for e in items if e.get("file") == "chapter.yu"
                and e["source"]["start"] >= target["end"]]

    assert following(entries) and following(opened) == following(entries)
    assert send("pdf", 2) == pdf
    assert send("latex", 2) == {"latex": tex}
    stale(1)

    # Closing the formula restores the ordinary source map. Each later edit
    # changes just one buffer and must carry the other inputs forward.
    build(3, {})
    assert view(3)[0] == entries
    build(4, {"chapter.yu": CHAPTER.replace("^2", "^3")})
    revised = send("latex", 4)["latex"]
    assert "x_{1}^{3}" in revised and "Summer tides" in revised
    build(5, {"refs.bib": BIB.replace("Summer", "Winter")})
    latest = send("latex", 5)["latex"]
    assert "Winter tides" in latest and "Summer tides" not in latest and "x_{1}^{3}" in latest
    assert "Wintertides" in text(send("pdf", 5))

    # A failed edit keeps its inputs, but only the earlier view is readable.
    saved = view(5)
    changes = {"main.yu": MAIN.replace("Survey", "Revised survey"), "refs.bib": None}
    failure = send("build", 6, changes=changes, english=True)
    assert "missing manuscript resource" in failure["error"] and "refs.bib" in failure["error"]
    stale(5)
    stale(6)
    assert view(5) == saved
    # Late changes cannot overwrite the still-unsaved title in the failed edit.
    late = send("build", 5, changes={"main.yu": MAIN}, english=True)
    assert late == {"error": "outdated preview"}
    build(7, {"refs.bib": BIB})
    repaired = send("latex", 7)["latex"]
    assert r"\title{Revised survey}" in repaired and "x_{1}^{3}" in repaired
    assert "Summer tides" in repaired and "Winter tides" not in repaired
    assert "Revisedsurvey" in text(send("pdf", 7))

    # Removing the chapter must invalidate module resolution as well.
    assert "error" in send("build", 8, changes={"chapter.yu": None}, english=True)
    stale(7)
    build(9, {"chapter.yu": CHAPTER})
    assert send("latex", 9) == {"latex": tex.replace("Survey", "Revised survey")}


def check_draft(send):
    source = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*

my folio() = layout::here().show + " / " + layout::pages().show
write_article manuscript::get()

...

本文 $sqrt(9)$ after.

\defer(sample="8 / 8",html="",folio)
"""
    raw = "$sqrt(9)$"
    start = source.encode().index(raw.encode())

    def opened(revision, spelling, **files):
        files["main.yu"] = source.replace(raw, spelling)
        reply = send("build", revision, changes=files, english=True,
                     reveal={"file": "main.yu", "start": start, "end": start + len(spelling.encode())})
        assert "error" not in reply and "draft" in reply["features"], reply

    def draft(spelling):
        reply = send("draft", 10, page=0, text=spelling)
        assert "error" not in reply and reply["deferred"] >= 1, reply.get("error")
        info = json.loads(reply["info"])
        assert info["execute"] == info["compile"] == 0, info
        assert not reply["patch"] and reply["paths"]
        return info["count"], json.loads(reply["view"])

    assert "error" in send("draft", 9, page=0, text="x")
    opened(10, raw, **{"chapter.yu": None, "refs.bib": None})
    original = send("pdf", 10)
    edit = "$sqrt(未完"
    _, partial = draft(edit)
    data = source.replace(raw, edit).encode()
    spans = [e["source"] for e in partial["map"]["entries"] if e["kind"] == "spelling"]
    assert b"".join(data[s["start"]:s["end"]] for s in spans) == edit.encode()
    assert draft("$sqrt(" + "abc " * 1000)[0] > 1
    assert draft(edit) == (1, partial)
    valid = "$sqrt(16)$"
    count, predicted = draft(valid)
    assert count == 1 and send("pdf", 10) == original
    opened(11, valid)
    # A newly compiled expansion has exactly the same glyphs and hit ranges.
    assert predicted == json.loads(send("view", 11, first=0, end=1)["view"])
    assert send("draft", 10, page=0, text=edit) == {"error": "outdated preview"}


def check_math_frames(send):
    # A literal fragment exercises the compositor directly. Keep failures
    # at the same boundary whether the next word closes the new frame or not.
    template = r"""use std::mark::format::*
use std::mark::article::*

my fragment = math {mathml:"FRAGMENT",}
write_article manuscript::get()

...

\fragment;
"""
    def build(rev, fragment):
        source = template.replace("FRAGMENT", fragment)
        return send("build", rev, changes={"main.yu": source}, english=False)

    cases = [
        ("<mrow><mi>x</mi>", "unclosed MathML"),
        ("<mrow></mrow>", "empty mrow"),
        ("<mrow><mi>x</mi></mrow></mrow>", "unmatched MathML close"),
        ("<mrow><mi>x<mn>1</mn></mi></mrow>", "extra child in mi"),
        ("</mrow>", "unmatched MathML close"),
        ("<mfrac><mi>x</mi></mfrac>", "missing child in mfrac"),
        ("<mrow><mi>x</mn></mrow>", "unsupported MathML element /mn"),
        ("<mover accent='true'><mi>x</mi><mspace width='1em'/></mover>", "unsupported math accent"),
    ]
    for rev, (fragment, error) in enumerate(cases, 1):
        reply = build(rev, fragment)
        assert reply.get("error") == f'run: Abort("{error}")', reply

    valid = [
        ("<mrow><mi>x</mi></mrow>", "𝑥"),
        ("<mrow><mi>x</mi></mrow><mrow><mn>2</mn></mrow>", "𝑥2"),
    ]
    for rev, (fragment, prefix) in enumerate(valid, len(cases) + 1):
        reply = build(rev, fragment)
        assert "error" not in reply, reply
        assert text(send("pdf", rev)).startswith(prefix)


def check_protocol(send):
    hello = send("hello")
    assert hello["version"] == 1
    assert {"latex", "draft", "reveal", "place", "request_id"} <= set(hello["features"])

    source = r"""use std::mark::format::*
use std::mark::slides::*

write_presentation manuscript::get()

...

\slide[Title]{
\place(x=420, y=90, width=240, height=180){Panel}

本文 $x+1$ after.
}
"""
    start = source.encode().index(b"$x+1$")
    reveal = {"file": "main.yu", "start": start, "end": start + 5}
    built = send("build", 1, changes={"main.yu": source}, english=True, reveal=reveal, request_id=1)
    assert built["features"] == hello["features"]
    before = send("pdf", 1, request_id=2)
    initial = send("view", 1, first=0, end=1, request_id=3)
    assert not initial["patch"] and initial["paths"]
    assert send("hello") == hello
    # Only a newer draft on this base supersedes the last successful one.
    draft = send("draft", 1, text="$bad(", page=0, request_id=5)
    assert draft["paths"] and not draft["patch"]
    for older in [4, 5]:
        late = send("draft", 1, text="$x$", page=0, request_id=older)
        assert late["error"] == "outdated draft request", late
    assert send("draft", 2, text="$x$", page=0, request_id=99)["error"] == "outdated preview"
    assert "error" not in send("draft", 1, text="$y$", page=0, request_id=6)
    assert send("pdf", 1, request_id=7) == before
    assert "error" in send("draft", 1, page=0, request_id=8)  # Missing text, identifiable header.
    assert send("view", 1, first=0, end=1)["view"] == initial["view"]

    # A build starts a new ID sequence. Only the accepted page can seed patches.
    page = send("build", 2, changes={}, english=True, request_id=1)
    assert json.loads(page["info"])["area"]["panels"][0]["x"] == 420
    assert send("draft", 1, text="$x$", page=0, request_id=5)["error"] == "outdated preview"
    moved = send("place", 2, panel=0, x=380, y=90, request_id=2)
    assert json.loads(moved["info"])["area"]["panels"][0]["x"] == 380
    assert not moved["patch"] and moved["paths"]
    assert send("place", 2, panel=0, x=400, y=90, request_id=1)["error"] == "outdated draft request"
    assert send("view", 2, first=0, end=1, base=1, request_id=3)["patch"]
    assert send("pdf", 2, request_id=4) == before


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        with editor(Path(sys.argv[1]).resolve(), tmp) as send:
            check(send)
            check_draft(send)
        with editor(Path(sys.argv[1]).resolve(), tmp) as send:
            check_protocol(send)
        with editor(Path(sys.argv[1]).resolve(), tmp) as send:
            check_math_frames(send)
        assert not any(Path(tmp).iterdir())
    print("Unsaved manuscript, formula spelling, canonical PDF and TeX, recovery and deferred drafts OK")
