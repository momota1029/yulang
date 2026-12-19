"""Exercise temporary slide placement through yumark_canvas, using YUMARK_FONTS."""
import json
from pathlib import Path
import sys
import tempfile

from yumark_editor import editor


PANEL = r"\place(y=90, width=220, x=420, height=120){図の中}"
OVERLAY = r"\place(x=510, wrap=false, width=165, height=80, y=180){重ねた箱}"
COMPUTED = r"\place(y=90, width=220, x=base + 20, height=120){図の中}"
SOURCE = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::slides::*

my base = 400
my folio() = layout::here().show + " / " + layout::pages().show

write_presentation manuscript::get()

...

\slide[線分の中点]{
PANEL

三つの点を順に結び、その両端を残したまま、中央の角を丸くしたい。まず、両側の線分をそれぞれ半分に分ける。二つの中点を結ぶと、図の赤い線分ができる。
}

\slide[二枚目]{
OVERLAY

この段落は図の位置が変わっても同じ位置にある。中点を求めるだけで、曲線をたどれる。
}
""".replace("PANEL", PANEL).replace("OVERLAY", OVERLAY)


def span(source, fragment, first=0):
    data = fragment.encode()
    at = source.index(data, first)
    return {"start": at, "end": at + len(data)}


def check_command(panel, source, command):
    data = source.encode()
    origin = panel["source"]
    target = span(data, command)
    assert origin["command"] == target, origin
    for key in ("x", "y"):
        if command == COMPUTED:
            assert origin.get(key) is None
            continue
        token = span(data, key + "=" + str(panel[key]), target["start"])
        token["start"] += 2
        assert token["end"] <= target["end"] and origin[key] == token, origin
    return target


def rewrite(source, panel, x, y):
    # Apply byte edits from the end, as both ranges refer to the original file.
    data = source.encode()
    edits = [(panel["source"][key], str(value).encode()) for key, value in (("x", x), ("y", y))]
    for r, value in sorted(edits, key=lambda e: e[0]["start"], reverse=True):
        data = data[:r["start"]] + value + data[r["end"]:]
    return data.decode()


def build(send, revision, source, reveal=None):
    reply = send("build", revision, changes={"main.yu": source}, english=True, reveal=reveal)
    assert "error" not in reply, reply.get("error")
    assert {"place", "reveal", "draft", "latex"} <= set(reply["features"])
    frame = json.loads(reply["info"])
    assert (frame["width"], frame["height"], frame["count"]) == (720, 405, 2)
    return frame["area"]["panels"]


def canonical(send, revision, page):
    reply = send("view", revision, first=page, end=page + 1)
    assert "error" not in reply and not reply["patch"], reply.get("error")
    runs, = reply["selection"]
    return json.loads(reply["view"]), "".join(run[-1] for run in runs)


def move(send, revision, panels, index, x, y, deferred=0):
    reply = send("place", revision, panel=index, x=x, y=y)
    assert "error" not in reply, reply.get("error")
    frame = json.loads(reply["info"])
    assert frame["compile"] == frame["execute"] == 0 and frame["count"] == 2
    assert reply["deferred"] >= deferred and not reply["patch"]
    # Only the chosen rectangle changes. A transient page cannot start a second drag.
    expected = [{k: v for k, v in p.items() if k != "source"} for p in panels]
    expected[index].update(x=x, y=y)
    moved = frame["area"]["panels"]
    assert all(p.get("source") is None for p in moved)
    assert [{k: v for k, v in p.items() if k != "source"} for p in moved] == expected
    view = json.loads(reply["view"])
    assert view["first"] == panels[index]["page"]
    page, = view["pages"]
    glyphs = {item[0] for item in page if item[0] >= 0}
    assert glyphs and glyphs == {key for key, _ in reply["paths"]}
    return view


def literal(view, paragraph):
    return [e["placement"] for e in view["map"]["entries"]
            if e["kind"] == "literal" and e["placement"]["paragraph"] == paragraph]


def check_placement(view, panel, x, y):
    entries = view["map"]["entries"]
    assert any(e["kind"] == "embedding" and e["source"] == panel["source"]["command"]
               for e in entries)
    first = literal(view, panel["first"])[0]
    assert (first["left"], first["top"]) == (x, y), first


def check_moves(send):
    panels = build(send, 1, SOURCE)
    wrap, overlay = panels
    assert wrap["wrap"] and not overlay["wrap"]
    check_command(wrap, SOURCE, PANEL)
    check_command(overlay, SOURCE, OVERLAY)
    pdf = send("pdf", 1)
    tex = send("latex", 1)["latex"]
    assert "{beamer}" in tex and "(420bp,90bp)" in tex
    original, _ = canonical(send, 1, 0)
    second, _ = canonical(send, 1, 1)
    check_placement(original, wrap, 420, 90)
    check_placement(second, overlay, 510, 180)

    # Coordinates may have different digit counts, in either order, with
    # other arguments between them. No engine-side edit has happened yet.
    moved = move(send, 1, panels, 0, 40, 115)
    check_placement(moved, wrap, 40, 115)
    body = literal(moved, wrap["end"])
    assert body and body != literal(original, wrap["end"])
    beside = [p for p in body if 115 <= p["top"] < 235]
    assert beside and min(p["left"] for p in beside) >= 40 + wrap["width"]
    above = move(send, 1, panels, 1, 35, 76)
    check_placement(above, overlay, 35, 76)
    assert literal(above, overlay["end"]) == literal(second, overlay["end"])
    assert move(send, 1, panels, 0, 40, 115) == moved

    for args in [{}, dict(panel=-1, x=10, y=5), dict(panel=2, x=10, y=5),
                 dict(panel=0, x=-1, y=5), dict(panel=0, x="10", y=5),
                 dict(panel=0, x=501, y=5), dict(panel=0, x=5, y=286),
                 dict(panel=0, x=2**32 - 1, y=5)]:
        assert "error" in send("place", 1, **args), args
    assert canonical(send, 1, 0)[0] == original and canonical(send, 1, 1)[0] == second
    assert send("pdf", 1) == pdf and send("latex", 1) == {"latex": tex}

    # Simulate mouse-up using just the reported ranges. The first command's
    # replacement has identical byte length. The second shortens by two bytes.
    updated = rewrite(rewrite(SOURCE, overlay, 35, 76), wrap, 40, 115)
    wrapped = PANEL.replace("y=90", "y=115").replace("x=420", "x=40")
    shifted = OVERLAY.replace("x=510", "x=35").replace("y=180", "y=76")
    assert updated == SOURCE.replace(PANEL, wrapped).replace(OVERLAY, shifted)
    first, last = build(send, 2, updated)
    check_command(first, updated, wrapped)
    check_command(last, updated, shifted)
    assert canonical(send, 2, 0)[0] == moved
    rebuilt, _ = canonical(send, 2, 1)
    assert rebuilt["pages"] == above["pages"]
    assert [e["placement"] for e in rebuilt["map"]["entries"]] == [
        e["placement"] for e in above["map"]["entries"]]
    assert send("place", 1, panel=0, x=40, y=115) == {"error": "outdated preview"}
    assert "(40bp,115bp)" in send("latex", 2)["latex"] and send("pdf", 2) != pdf


def spelling(view, source):
    data = source.encode()
    ranges = [e["source"] for e in view["map"]["entries"] if e["kind"] == "spelling"]
    return b"".join(data[r["start"]:r["end"]] for r in ranges).decode()


def check_expression(send):
    # A literal y does not turn a computed x into a writable pair.
    source = SOURCE.replace(PANEL, COMPUTED)
    panel, _ = build(send, 3, source)
    target = check_command(panel, source, COMPUTED)
    assert "error" in send("place", 3, panel=0, x=40, y=115)
    pdf = send("pdf", 3)
    tex = send("latex", 3)["latex"]

    build(send, 4, source, {"file": "main.yu", **target})
    opened, _ = canonical(send, 4, 0)
    assert spelling(opened, source) == COMPUTED
    partial = COMPUTED.replace("base + 20", "base + (")
    reply = send("draft", 4, page=0, text=partial)
    assert "error" not in reply, reply.get("error")
    frame = json.loads(reply["info"])
    assert frame["compile"] == frame["execute"] == 0
    assert spelling(json.loads(reply["view"]), source.replace(COMPUTED, partial)) == partial
    assert send("pdf", 4) == pdf and send("latex", 4) == {"latex": tex}


def check_folios(send):
    # The page numbers are captured in different frames. Moving a single
    # panel must lay out both pages, without a fresh manuscript evaluation.
    folio = r'\defer(sample="0",html="",folio)'
    source = SOURCE.replace("したい。", "したい。" + folio).replace("たどれる。", "たどれる。" + folio)
    panels = build(send, 5, source)
    assert "1 / 2" in canonical(send, 5, 0)[1] and "2 / 2" in canonical(send, 5, 1)[1]
    moved = move(send, 5, panels, 0, 40, 115, deferred=2)
    check_placement(moved, panels[0], 40, 115)
    updated = rewrite(source, panels[0], 40, 115)
    build(send, 6, updated)
    assert canonical(send, 6, 0)[0] == moved

    # A failed edit keeps the old image visible, but neither revision may drag.
    failed = send("build", 7, changes={"main.yu": updated.replace("x=40,", "x=700,")}, english=True)
    assert "error" in failed
    for revision in (6, 7):
        assert "error" in send("place", revision, panel=0, x=20, y=90)


def check_generated(send):
    # These slides share the same quoted program. Dragging one should never
    # overwrite the other, even though they have identical literal positions.
    source = r"""use std::mark::format::*
use std::mark::slides::*

my title = '[図]
my framed = '{\place(x=420,y=90,width=200,height=60){引用}}
write_presentation manuscript::get()

...

\slide(title, framed)

\slide(title, framed)
"""
    panels = build(send, 8, source)
    assert len(panels) == 2 and all(p.get("source") is None for p in panels)
    for index in range(2):
        assert "error" in send("place", 8, panel=index, x=35, y=70)

    aliased = SOURCE.replace("slides::*", "slides::{*, place as pin}")
    aliased = aliased.replace(PANEL, PANEL.replace(r"\place", r"\pin"))
    first, second = build(send, 9, aliased)
    assert first.get("source") is None
    assert "error" in send("place", 9, panel=0, x=35, y=70)
    check_command(second, aliased, OVERLAY)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        with editor(Path(sys.argv[1]).resolve(), tmp) as send:
            check_moves(send)
            check_expression(send)
            check_folios(send)
            check_generated(send)
        assert not any(Path(tmp).iterdir())
    print("Slide placement, temporary geometry, expression spelling and canonical exports OK")
