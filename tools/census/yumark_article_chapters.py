"""Check the multi-file paper against cold builds or compare two release sessions."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import tempfile
import time

from pypdf import PdfReader
from yumark_article import SYMBOLS, chars
from yumark_session import timings

BOOK = Path(__file__).resolve().parents[2] / "examples/yumark_article"


def fonts():
    def font(name):
        return subprocess.check_output(["kpsewhich", name], text=True).strip()
    return [SYMBOLS, font("STIXTwoMath-Regular.otf"), font("HaranoAjiMincho-Regular.otf"),
            "--body", font("HaranoAjiGothic-Medium.otf")]


@contextmanager
def editor(binary, args, log=None):
    with subprocess.Popen([binary, "--session", *args], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=log, text=True) as process:
        def build():
            process.stdin.write("build\n")
            process.stdin.flush()
            return json.loads(process.stdout.readline())
        try:
            yield build
        finally:
            process.stdin.close()
            process.wait(timeout=10)
        assert process.returncode == 0


def revisions(method):
    original = method.read_text()
    # One glyph, with no change to the value of the sum.
    changed = original.replace("1^2+", "1^3+")
    assert sum(x != y for x, y in zip(original, changed, strict=True)) == 1
    inserted = changed.replace("#:cost ", "#:setup 準備\n\n段落の条件を固定する。\n\n#:cost ")
    yield "original", original, False, 2
    yield "formula", changed, True, 2
    yield "section", inserted, False, 3


def check_links(html, pdf, mapping, section):
    headings = ["どこで段落を切れるか", "余白を数える", "最小値の確かめ方", "最終ページを除くとき"]
    if section == 3:
        headings.insert(1, "準備")
    titles = [f"{i}　{title}" for i, title in enumerate(headings, 1)]
    label = f"式({section}.1)"
    links = re.findall(r"<a href='#(p\d+)'[^>]*>([^<]*)</a>", html)
    targets = re.findall(r"<strong id='(p\d+)'[^>]*>([^<]*)</strong>", html)
    assert [s for _, s in targets] == titles, targets
    [eq] = re.findall(r"<math display='block' id='(p\d+)'[^>]*data-file='method.yu'", html)
    assert links == targets + [(eq, label)] * 2 + [(targets[0][0], "第1節")], links
    assert re.findall(r"<span class='tag'[^>]*>([^<]+)</span>", html) == [label[1:]]
    assert "data-file='introduction.yu'" in html and "data-file='conclusion.yu'" in html
    body = "".join(c[0] for c in chars(pdf))
    assert body.count(label) == 2 and "第1節" in body, body
    files = {p: p.read_bytes() for p in Path(mapping["file"]).parent.glob("*.yu")}
    by_site = {}
    for e in mapping["entries"]:
        path = Path(e.get("file", mapping["file"]))
        a, b = e["source"]["start"], e["source"]["end"]
        assert 0 <= a < b <= len(files[path])
        raw = files[path][a:b].decode()
        if e["kind"] == "embedding":
            by_site.setdefault((path.name, raw), e["placement"])
    assert ("introduction.yu", r"\ref:costall;") in by_site
    assert ("conclusion.yu", r"\ref:rule;") in by_site
    pages = PdfReader(pdf).pages
    destinations = []
    for page in pages:
        for ref in page.get("/Annots", []):
            dest = ref.get_object()["/Dest"]
            destinations.append((dest[0].idnum, float(dest[3])))
    def destination(item):
        page = pages[item["page"]]
        return page.indirect_reference.idnum, float(page.mediabox.height) - item["top"]
    def matches(actual, expected):
        return actual[0] == expected[0] and abs(actual[1] - expected[1]) < .02
    # The title and page number in each outline row link to the same heading.
    for i, title in enumerate(headings):
        [pos] = [v for (_, k), v in by_site.items() if k.startswith("#") and k.endswith(title)]
        assert all(matches(destinations[j], destination(pos)) for j in (2*i, 2*i+1))
        assert body.count(titles[i].replace("　", "")) == 2
        assert titles[i].replace("　", "") + str(pos["page"] + 1) in body
    [formula] = [v for (file, k), v in by_site.items() if file == "method.yu" and "costall" in k and k.startswith("$$")]
    assert sum(matches(d, destination(formula)) for d in destinations) == 2
    assert destinations[-1] == destinations[0]


def check(binary, folder):
    main = folder / "main.yu"
    method = folder / "method.yu"
    pdf, html = folder / "edited.pdf", folder / "edited.html"
    flow = ["--map", "--flow", main, pdf, *fonts()]
    web = ["--html", main, html]
    with editor(binary, flow) as paper, editor(binary, web) as page:
        previous = (b"", b"")
        for name, text, hit, section in revisions(method):
            method.write_text(text)
            result, browser = paper(), page()
            for answer in (result, browser):
                assert answer["ok"] and answer["reused"] == hit, (name, answer.get("error"))
            if name != "original":
                assert result["reused_paragraphs"] > 0
            fresh = folder / "fresh.pdf"
            cold = subprocess.check_output([binary, *flow[:3], fresh, *flow[4:]], timeout=60)
            subprocess.run([binary, *web[:2], fresh.with_suffix(".html")], check=True, timeout=60)
            assert result["map"] == json.loads(cold)
            assert pdf.read_bytes() == fresh.read_bytes() != previous[0]
            assert html.read_bytes() == fresh.with_suffix(".html").read_bytes() != previous[1]
            check_links(html.read_text(), pdf, result["map"], section)
            previous = pdf.read_bytes(), html.read_bytes()
            print(name, "reused code", hit, "reused paragraphs", result["reused_paragraphs"])
        method.write_text(text.replace("costall", "missing", 1))
        for build, path, data in zip([paper, page], [pdf, html], previous, strict=True):
            answer = build()
            assert not answer["ok"] and "costall" in answer["error"], answer.get("error")
            assert data == path.read_bytes()


def compare(before, after, folder):
    method = folder / "method.yu"
    inputs = [text for _, text, _, _ in revisions(method)][:2]
    outputs = [folder / name for name in ("before.pdf", "after.pdf")]
    command = ["--timings", "--map", "--flow", folder / "main.yu"]
    faces = fonts()
    started = time.monotonic()
    with tempfile.TemporaryFile("w+") as left, tempfile.TemporaryFile("w+") as right:
        with editor(before, [*command, outputs[0], *faces], left) as baseline, \
                editor(after, [*command, outputs[1], *faces], right) as candidate:
            for i in range(4):
                method.write_text(inputs[i % 2])
                results = [None, None]
                for j in ([0, 1] if i % 2 == 0 else [1, 0]):
                    answer = (baseline, candidate)[j]()
                    assert answer["ok"] and answer["reused"] == (j == 1 and i > 0)
                    results[j] = answer["map"]
                assert results[0] == results[1]
                assert outputs[0].read_bytes() == outputs[1].read_bytes()
        for log in [left, right]:
            log.seek(0)
            rows = list(timings(log.read()))
            assert len(rows) == 4
            for stage in ["compile", "execute", "total"]:
                values = [(sum(r.values()) if stage == "total" else r[stage]) / 1e6 for r in rows[1:]]
                print(stage, values, "median", statistics.median(values))
    print("elapsed seconds", time.monotonic() - started)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--before", type=Path, help="measure against the version without rebinding")
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for source in BOOK.glob("*.yu"):
            shutil.copyfile(source, folder / source.name)
        if opts.before:
            compare(opts.before, opts.binary, folder)
        else:
            check(opts.binary, folder)
