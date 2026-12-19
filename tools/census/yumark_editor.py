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
        def send(op, revision, **args):
            request = {"op": op, "revision": revision, **args}
            process.stdin.write(json.dumps(request).encode() + b"\n")
            process.stdin.flush()
            line = process.stdout.readline()
            assert line.endswith(b"\n"), (op, revision, line)
            reply = json.loads(line)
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


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        with editor(Path(sys.argv[1]).resolve(), tmp) as send:
            check(send)
        assert not any(Path(tmp).iterdir())
    print("Unsaved manuscript, formula spelling, canonical PDF and TeX, deletion and recovery OK")
