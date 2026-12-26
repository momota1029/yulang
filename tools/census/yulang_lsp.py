"""Exercise the shipped stdio server, including incremental UTF-16 edits."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile


class Client:
    def __init__(self, server):
        self.server = server
        self.ident = 0
        self.diagnostics = {}

    def send(self, method, params, ident=None):
        message = dict(jsonrpc="2.0", method=method, params=params)
        if ident is not None:
            message["id"] = ident
        data = json.dumps(message, ensure_ascii=False).encode()
        self.server.stdin.write(f"Content-Length: {len(data)}\r\n\r\n".encode() + data)
        self.server.stdin.flush()

    def request(self, method, **params):
        self.ident += 1
        self.send(method, params, self.ident)
        while True:
            stream = self.server.stdout
            header = stream.readline()
            assert header.startswith(b"Content-Length: "), header
            size = int(header.split(b":")[1])
            assert stream.readline() == b"\r\n"
            msg = json.loads(stream.read(size))
            if "method" in msg:
                assert msg["method"] == "textDocument/publishDiagnostics", msg
                notice = msg["params"]
                self.diagnostics[notice["uri"]] = notice
            else:
                assert msg["id"] == self.ident and "result" in msg, msg
                return msg["result"]

    def open(self, uri, source):
        self.send("textDocument/didOpen", dict(textDocument=dict(
            uri=uri, text=source, version=1, languageId="yulang")))

    def change(self, uri, version, *changes):
        self.send("textDocument/didChange", dict(textDocument=dict(uri=uri, version=version),
                                               contentChanges=changes))

    def query(self, uri, name, line=0, col=0):
        return self.request("textDocument/" + name, textDocument=dict(uri=uri),
                            position=dict(line=line, character=col))

    def references(self, uri, line, col, declarations=True):
        return self.request("textDocument/references", textDocument=dict(uri=uri),
                            position=dict(line=line, character=col),
                            context=dict(includeDeclaration=declarations))

    def close(self, uri):
        self.send("textDocument/didClose", dict(textDocument=dict(uri=uri)))
        assert self.query(uri, "hover") is None
        assert not self.diagnostics[uri]["diagnostics"]


def span(line, start, end):
    return dict(start=dict(line=line, character=start), end=dict(line=line, character=end))


def local_hovers(client, root):
    uri = (root / "局所.yu").as_uri()
    line = "        each [(c+x, c, c, c-y)]"
    client.open(uri, f"""my threads n =
    my c = 10200
    my lines = nondet::list:
        my x = std::int::div(10000 * each 1..<n, n)
        my y = 10000 - x
{line}
    lines
""")

    def expect(row, col, expected):
        info = client.query(uri, "hover", row, col)
        assert not client.diagnostics[uri]["diagnostics"], client.diagnostics[uri]
        assert info["contents"]["value"] == expected, info

    expect(1, 7, "c: int")
    expect(2, 7, "lines: list (int, int, int, int)")
    expect(3, 11, "x: int")
    expect(4, 11, "y: int")
    for col in [line.index("c+"), line.index("c,"), line.rindex("c,"), line.index("c-")]:
        expect(5, col, "c: int")
        assert client.query(uri, "definition", 5, col) == dict(uri=uri, range=span(1, 7, 8))
    items = client.query(uri, "completion", 5, line.index("c+") + 1)["items"]
    assert next(item for item in items if item["label"] == "c")["detail"] == "int", items
    client.change(uri, 2, dict(text="my f() =\n    my c = 10200\n    c"))
    expect(2, 4, "c: int")
    client.change(uri, 3, dict(range=span(1, 11, 16), text='"hello"'))
    expect(1, 7, "c: str")
    expect(2, 4, "c: str")
    client.close(uri)


def heading_navigation(client, root):
    uri = (root / "見出し.yu").as_uri()
    source = "\r\n".join([
        "use std::mark::typeset::*", "use std::mark::article::*",
        "write_article manuscript::get()", "", "...", "",
        "#:intro 序🦋", r"See \intro;.", "  ###:子 小見出し", "Text",
        "### Skip", "Text", "## Next", "Text", "# Last", "Text",
    ])

    def outline():
        return client.request("textDocument/documentSymbol", textDocument=dict(uri=uri))

    client.open(uri, source)
    original = outline()
    assert not client.diagnostics[uri]["diagnostics"], client.diagnostics[uri]
    first, last = original
    assert first["name"] == "序🦋" and first["detail"] == "#:intro"
    assert first["selectionRange"] == span(6, 8, 11)
    assert first["range"] == dict(start=dict(line=6, character=0), end=dict(line=14, character=0))
    assert last["range"]["end"] == dict(line=15, character=4)
    sub = first["children"]
    assert [s["name"] for s in sub] == ["小見出し", "Skip", "Next"], original
    assert sub[0]["detail"] == "###:子" and sub[0]["selectionRange"] == span(8, 8, 12)
    assert sub[0]["range"]["start"] == dict(line=8, character=2)
    assert [s["range"]["end"] for s in sub] == [dict(line=n, character=0) for n in (10, 12, 14)]

    # Promote a sibling and replace a surrogate pair, then undo both edits.
    client.change(uri, 2, dict(range=span(10, 0, 2), text=""),
                  dict(range=span(6, 9, 11), text="章"))
    first, promoted, last = outline()
    assert first["name"] == "序章" and first["selectionRange"] == span(6, 8, 10)
    assert first["range"]["end"] == dict(line=10, character=0)
    assert promoted["name"] == "Skip" and promoted["children"][0]["name"] == "Next"
    client.change(uri, 3, dict(range=span(6, 9, 10), text="🦋"),
                  dict(range=span(10, 0, 0), text="##"))
    assert outline() == original
    target = dict(uri=uri, range=span(6, 2, 7))
    assert client.query(uri, "definition", 7, 6) == target
    assert target in client.references(uri, 7, 6)
    assert "intro: label" in client.query(uri, "hover", 7, 6)["contents"]["value"]
    client.close(uri)


def bibliography(client, root, legend):
    # Only virtual buffers. The script's path and its requested resource
    # do not exist on disk. No evaluation is needed for navigation.
    sample = Path("examples/yumark_sources")
    bib, tables, main = [(root / name).as_uri() for name in ("refs.bib", "refs.toml", "main.yu")]
    other = (root / "elsewhere/refs.toml").as_uri()
    source = (sample / "main.yu").read_text().replace("#:condition", "#:check").replace(
        'い\\bib("check")', 'い📚\\bib("check")')
    before = source.split('"check"')[0] + '"'
    line, col = before.count("\n"), len(before.split("\n")[-1].encode("utf-16-le")) // 2
    mention = dict(uri=main, range=span(line, col, col+5))
    text = (sample / "refs.bib").read_text().replace("\n", "\r\n")
    client.open(main, source)
    client.open(bib, text)
    client.open(tables, '["check"]\r\ntitle = "確認"\r\n["a\\u002Eb"]\ntitle = "題"')
    client.open(other, '[check]\ntitle = "unrelated"\n[secret]\nyear = 2026')
    tokens = client.query(tables, "semanticTokens/full")["data"]
    assert tokens[:5] == [0, 1, 7, legend.index("label"), 1], tokens
    for uri in (main, bib, tables, other):
        assert not client.diagnostics[uri]["diagnostics"], client.diagnostics[uri]

    def items(at=col):
        return client.query(main, "completion", line, at)["items"]

    matches = client.references(main, line, col + 1)
    assert len(matches) == 3 and mention in matches, matches
    assert dict(uri=bib, range=span(2, 6, 11)) in matches
    assert dict(uri=tables, range=span(0, 1, 8)) in matches
    assert client.references(tables, 0, 2, False) == [mention]
    assert client.references(bib, 2, 6) == matches
    assert client.query(main, "definition", line, col + 1) is None
    hover = client.query(main, "hover", line, col + 1)
    assert "refs.bib、refs.toml" in hover["contents"]["value"] and hover["range"] == mention["range"]
    hit, = items(col + 2)
    assert hit["detail"] == "refs.bib、refs.toml"
    assert hit["textEdit"] == dict(newText="check", range=mention["range"])
    # A short key is an identifier. Keep both the colon and the terminator
    # outside the replacement, even when the line also has an emoji.
    short = source.replace(r'\bib("check")', r'\bib:check;')
    client.change(main, 2, dict(text=short))
    start = col - 1
    key = span(line, start, start + 5)
    assert client.query(main, "hover", line, start + 1)["range"] == key
    assert client.references(tables, 0, 2, False) == [dict(uri=main, range=key)]
    edits = [item["textEdit"] for item in items(start)]
    assert edits == [dict(range=key, newText=k) for k in ("check", "rules")], edits
    client.change(main, 3, dict(text=source))
    client.change(main, 4, dict(range=mention["range"], text=""))
    assert [i["label"] for i in items()] == ["a.b", "check", "rules"]
    assert all(i["textEdit"]["range"] == span(line, col, col) for i in items())

    client.change(bib, 2, dict(range=span(2, 6, 11), text="check-v2:論"))
    client.change(bib, 1, dict(text="broken"))
    client.close(tables)
    assert [i["label"] for i in items()] == ["check-v2:論", "rules"]
    client.change(main, 5, dict(range=span(line, col, col), text="check-v2:論"))
    assert items(col+7)[0]["textEdit"]["range"] == span(line, col, col+10)
    assert client.references(bib, 2, 7, False) == [dict(uri=main, range=span(line, col, col+10))]

    client.change(bib, 3, dict(text='% 文献📚\r\n@misc{b,title ? {題}}'))
    assert not items()
    problem, = client.diagnostics[bib]["diagnostics"]
    assert problem["range"]["start"] == dict(line=1, character=14), problem
    client.change(bib, 4, dict(text=text))
    assert [i["label"] for i in items()] == ["check", "rules"]
    assert not client.diagnostics[bib]["diagnostics"]
    client.close(bib)
    assert not items()
    client.close(other)
    client.close(main)


def saved_modules(client, root):
    # The entry stays open and unchanged while the search result changes.
    # The first two roots share a transitive search for the same child.
    folder = root / "章 🦋"
    folder.mkdir()
    parent = (folder / "paper.yu").as_uri()
    middle = folder / "part.yu"
    middle.write_text("pub mod late;")
    child = folder / "part" / "late" / "mod.yu"
    child.parent.mkdir(parents=True)
    other = folder / "late.yu"
    client.open(parent, "mod part;\nsay part::late::value")
    client.open(middle.as_uri(), middle.read_text())

    def target():
        return client.query(parent, "definition", 1, 17)

    def problem(word):
        assert target() is None
        event = client.diagnostics[middle.as_uri()]
        issue, = event["diagnostics"]
        assert word in issue["message"], event
        assert event["version"] == 1, event

    def save(path):
        client.send("textDocument/didSave", dict(textDocument=dict(uri=path.as_uri())))

    problem("Missing")
    source = "// 新規\nour value = 7"
    client.open(child.as_uri(), source)
    child.write_text(source)
    save(child)
    expected = dict(uri=child.as_uri(), range=span(1, 4, 9))
    assert target() == expected, client.diagnostics
    for uri in (parent, middle.as_uri()):
        assert client.diagnostics[uri] == dict(uri=uri, version=1, diagnostics=[])
    assert expected in client.references(parent, 1, 17)

    # A second candidate changes the result even if the contents match.
    client.open(other.as_uri(), source)
    other.write_text(source)
    save(other)
    problem("Conflict")
    assert not client.references(parent, 1, 17)
    client.close(other.as_uri())
    other.unlink()
    save(child)
    assert target() == expected, client.diagnostics
    assert not client.diagnostics[middle.as_uri()]["diagnostics"]
    for uri in (child.as_uri(), middle.as_uri(), parent):
        client.close(uri)


def formula_paper(client, root):
    # The authoring comparison uses a long inline preamble. Use a release
    # build, since the parser guards stack bytes, not the number of nodes.
    uri = (root / "formulas.yu").as_uri()
    template = Path("notes/verification/yumark-math-script.yu").read_text()
    prefix = template.split("\n...\n", 1)[0] + "\n...\n"
    row = "$$x^2+1$$\n\n"
    source = prefix + row * 100
    line = (prefix + row * 50).count("\n")
    assert source.splitlines()[line][2] == "x"
    lines = prefix.splitlines()
    definition = next(i for i, text in enumerate(lines) if text.startswith("my matrix "))
    param = lines[definition].index("cells:")
    use = next(i for i, text in enumerate(lines) if "widths[j]-cells[k+1]" in text)
    col = lines[use].index("cells[")
    client.open(uri, source)
    for version, replacement in enumerate((None, "y", "x"), 1):
        if replacement:
            client.change(uri, version, dict(range=span(line, 2, 3), text=replacement))
        info = client.query(uri, "hover", use, col)
        event = client.diagnostics[uri]
        assert event["version"] == version and not event["diagnostics"], event["diagnostics"][:2]
        assert info and info["contents"]["value"] == "cells: list int", info
        assert info["range"] == span(use, col, col + 5)
        target = client.query(uri, "definition", use, col)
        assert target == dict(uri=uri, range=span(definition, param, param + 5)), target
    client.close(uri)


def standard_library(client, root):
    uri = (root / "standard.yu").as_uri()
    client.open(uri, "say: std::int::div(9,3)")
    hover = client.query(uri, "hover", 0, 16)
    assert hover["range"] == span(0, 15, 18), hover
    assert "std::int\npub div x y\nint -> int -> int" in hover["contents"]["value"], hover
    assert "Display" in client.query(uri, "hover", 0, 1)["contents"]["value"]
    assert client.query(uri, "definition", 0, 16) is None
    assert client.query(uri, "completion", 0, 17)["items"] == [
        dict(label="div", textEdit=dict(range=span(0, 15, 18), newText="div"))]

    def complete(version, source):
        client.change(uri, version, dict(text=source))
        lines = source.splitlines()
        result = client.query(uri, "completion", len(lines)-1, len(lines[-1]))
        return [item["label"] for item in result["items"]]

    assert "div" in complete(2, "say: std::int::")
    modules = set(complete(3, "use std::mark::"))
    assert {"ams", "jlreq", "article"} <= modules and "amsmath" not in modules
    assert complete(4, "use std::int::div as quotient\nsay: quo") == ["quotient"]
    complete(5, "use std::int::div as quotient\nsay: quotient 4 2")
    assert "pub div x y" in client.query(uri, "hover", 1, 7)["contents"]["value"]
    assert complete(6, "use std::int::* without div\nsay: di") == []
    assert complete(7, 'say "std::int::di"') == []
    assert not client.query(uri, "completion", 0, 17)["items"]
    complete(8, "my say x = x\nmy result = say 2")
    assert client.query(uri, "hover", 1, 13)["contents"]["value"].startswith("say: ")
    assert {"article", "math"} <= set(complete(9, "use std::mark::ams::"))
    client.close(uri)


def realm_receivers(client, root):
    # A lexical module cannot capture a realm/ path. Check both the
    # declared list and the array on the other side of the band boundary.
    source = root / "sequences.yu"
    source.write_text("pub values: list int = [1,2]\npub data: array int = [1,2]\n", encoding="utf-8")
    uri = (root / "read_sequences.yu").as_uri()
    client.open(uri, "mod sequences:\n    pub values = 0\n"
                     "use realm/sequences::{values, data}\nvalues.first\ndata.first")
    for line, name, receiver in [(3, "values", "list"), (4, "data", "array")]:
        info = client.query(uri, "hover", line, len(name) + 1)
        assert not client.diagnostics[uri]["diagnostics"], client.diagnostics[uri]
        assert info["contents"]["value"] == f"first: opt int\nReceiver: {receiver} int", info
        target = client.query(uri, "definition", line, 1)
        assert target["uri"] == source.as_uri(), target
    client.close(uri)


def realm_env(root):
    return dict(os.environ, YULANG_LIB_DIR=str(root / "lib"),
                XDG_CACHE_HOME=str(root / "cache"), LOCALAPPDATA=str(root / "cache"))


def pinned_receivers(client, root, cli):
    project = root / "locked"
    src = project / "theme"
    src.mkdir(parents=True)
    paper = project / "paper.yu"
    lock = project / "yulang.lock"
    text = "use local/theme/colors::palette v1.9\nsay: palette.first\n"
    paper.write_text(text, encoding="utf-8")

    def run(*args):
        return subprocess.run([cli, *args], cwd=project, env=realm_env(root), check=True,
                              stdout=subprocess.PIPE, text=True, timeout=30).stdout

    for patch, kind in [(12, "list"), (13, "array")]:
        manifest = f'[realm]\nname="theme"\nversion="1.9.{patch}"\n'
        (src / "realm.toml").write_text(manifest, encoding="utf-8")
        (src / "colors.yu").write_text(f"pub palette: {kind} int = [{patch}]\n", encoding="utf-8")
        run("realm", "install", "theme")
        if patch == 12:
            run("lock", "paper.yu")

    uri = paper.as_uri()

    def verify(patch, kind, record):
        target = client.query(uri, "definition", 1, 6)
        info = client.query(uri, "hover", 1, 14)
        assert not client.diagnostics[uri]["diagnostics"], client.diagnostics[uri]
        source = root / "lib/realms/local/theme" / f"1.9.{patch}/colors.yu"
        assert target["uri"] == source.resolve(strict=True).as_uri(), target
        assert info["contents"]["value"] == f"first: opt int\nReceiver: {kind} int", info
        assert lock.read_bytes() == record

    before = lock.read_bytes()
    client.open(uri, text)
    verify(12, "list", before)
    client.change(uri, 2, dict(text=text.replace("v1.9", "v1.9.13")))
    verify(13, "array", before)
    assert run("run", "paper.yu") == "just 12\n"
    client.change(uri, 3, dict(text=text))
    verify(12, "list", before)

    run("lock", "--update", "paper.yu")
    after = lock.read_bytes()
    assert after != before
    client.send("textDocument/didSave", dict(textDocument=dict(uri=uri)))
    verify(13, "array", after)
    assert run("run", "paper.yu") == "just 13\n"
    client.close(uri)
    assert lock.read_bytes() == after


def selections(client, root):
    uri = (root / "dot.yu").as_uri()
    source = 'say "和🦋".'
    start = len(source.encode("utf-16-le")) // 2
    client.open(uri, source)

    def items(line, col):
        return client.query(uri, "completion", line, col)["items"]

    all_names = {item["label"] for item in items(0, start)}
    assert {"trim", "split", "repeat"} <= all_names and "map" not in all_names, all_names
    client.change(uri, 2, dict(range=span(0, start, start), text="tr"))
    matches = items(0, start+2)
    assert all(item["label"].startswith("tr") for item in matches), matches
    trim = next(item for item in matches if item["label"] == "trim")
    assert trim["kind"] == 2 and trim["detail"] == "str", trim
    assert trim["textEdit"] == dict(newText="trim", range=span(0, start, start+2))
    client.change(uri, 3, dict(range=trim["textEdit"]["range"], text=trim["label"]))
    info = client.query(uri, "hover", 0, start+1)
    assert info["contents"]["value"] == "trim: str\nReceiver: str", info
    assert info["range"] == span(0, start, start+4), info
    assert not client.diagnostics[uri]["diagnostics"]
    assert items(0, start+2)[0]["textEdit"]["range"] == span(0, start, start+4)

    # §4b.1. Both receivers share first, but a list use must leave the
    # array information available at the original binding.
    client.change(uri, 4, dict(text="my xs = [1,2]; xs.first\nmy ys: list int = xs; ys.first"))
    for line, col, receiver in [(0, 19, "array"), (1, 26, "list")]:
        info = client.query(uri, "hover", line, col)
        assert info["contents"]["value"] == f"first: opt int\nReceiver: {receiver} int", info
    client.change(uri, 5, dict(text="my f(p: {value: int}) = p.va"))
    fields = items(0, len("my f(p: {value: int}) = p.va"))
    assert [(x["label"], x["kind"], x["detail"]) for x in fields] == [("value", 5, "int")], fields

    # A trailing argument can extend the incomplete declaration's scope.
    # Retain the other names and avoid preferring a value without type evidence.
    for v, call in enumerate(["f(", "f ", "f: "], 6):
        line = "my g(a: str, z: int) = " + call
        client.change(uri, v, dict(text="my f(n: int) = n\n" + line))
        result = items(1, len(line))
        assert result[0]["label"] == "z" and result[0]["detail"] == "int", result
        assert result[0]["sortText"].startswith("0"), result
        assert any(i["label"] == "a" and "sortText" not in i for i in result), result
    client.change(uri, 9, dict(text="my f x = x\nmy a = 1\nf("))
    assert not any("sortText" in i for i in items(2, 2))

    # The preceding drawing helper has no open signature. It must not
    # hide the method type on the loop element in the following statement.
    paper = Path(__file__).resolve().parents[2] / "examples/yumark_graphics/main.yu"
    source = paper.read_text()
    line, text = next((i, t) for i, t in enumerate(source.splitlines()) if "(i*15).show" in t)
    start = text.index(".show")+1
    client.change(uri, 10, dict(text=source))
    info = client.query(uri, "hover", line, start+1)
    assert info["contents"]["value"] == "show: str\nReceiver: int", info
    assert not client.diagnostics[uri]["diagnostics"]
    client.change(uri, 11, dict(range=span(line, start, start+4), text=""))
    show = next(item for item in items(line, start) if item["label"] == "show")
    assert show["detail"] == "str"
    client.change(uri, 12, dict(range=show["textEdit"]["range"], text="show"))
    assert client.query(uri, "hover", line, start+1) == info
    assert not client.diagnostics[uri]["diagnostics"]
    client.close(uri)


def check(client, root, formulas, cli=None):
    caps = client.request("initialize", processId=None, rootUri=root.as_uri(),
                          capabilities={"textDocument": {"documentSymbol": {
                              "hierarchicalDocumentSymbolSupport": True}}})["capabilities"]
    assert caps["positionEncoding"] == "utf-16" and caps["referencesProvider"]
    assert caps["documentSymbolProvider"]
    assert "." in caps["completionProvider"]["triggerCharacters"]
    legend = caps["semanticTokensProvider"]["legend"]["tokenTypes"]
    client.send("initialized", {})
    heading_navigation(client, root)
    local_hovers(client, root)
    uri = (root / "試作 🦋.yu").as_uri()
    prefix = 'say "和文 🦋"; '
    width = len(prefix.encode("utf-16-le")) // 2
    source = "my inc(n: int) = n + 1\r\n" + prefix + "inc 2"
    client.open(uri, source)
    hover = client.query(uri, "hover", 1, width + 1)
    assert not client.diagnostics[uri]["diagnostics"], client.diagnostics[uri]
    assert hover["contents"]["value"].startswith("inc: int"), hover
    assert hover["range"] == span(1, width, width + 3), hover
    definition = client.query(uri, "definition", 1, width + 2)
    assert definition == dict(uri=uri, range=span(0, 3, 6)), definition
    uses = client.references(uri, 1, width + 2)
    assert uses == [definition, dict(uri=uri, range=span(1, width, width + 3))], uses
    assert client.references(uri, 0, 4, False) == uses[1:]
    data = client.query(uri, "semanticTokens/full")["data"]
    line = col = 0
    indexed = {}
    for i in range(0, len(data), 5):
        dy, dx, length, kind, flags = data[i:i+5]
        line += dy
        col = dx if dy else col + dx
        indexed[line, col] = (legend[kind], length, flags)
    assert indexed[0, 3] == ("function", 3, 1)
    assert indexed[0, 7] == ("parameter", 1, 1)
    assert indexed[1, width] == ("function", 3, 0), indexed
    client.change(uri, 2, dict(range=span(1, width+4, width+5), text="true"))
    client.query(uri, "hover")
    assert client.diagnostics[uri]["version"] == 2
    assert client.diagnostics[uri]["diagnostics"][0]["range"]["start"]["line"] == 1
    client.change(uri, 3, dict(text=source), dict(range=span(1, width+2, width+5), text=""))
    items = client.query(uri, "completion", 1, width+2)["items"]
    assert [item["label"] for item in items] == ["inc"], items
    client.change(uri, 4, dict(text=source))
    client.change(uri, 3, dict(text="my bad = ("))
    client.query(uri, "hover")
    assert client.diagnostics[uri] == dict(uri=uri, version=4, diagnostics=[])
    broken = prefix + "]\r\nmy ok = 3\r\nmy open = [(1"
    extra = span(0, width, width+1)
    end = len("my open = [(1")
    missing = span(2, end, end)
    client.change(uri, 5, dict(text=broken))
    client.query(uri, "hover")
    problems = client.diagnostics[uri]["diagnostics"]
    assert [p["range"] for p in problems] == [extra, missing, missing], problems
    assert [p["message"] for p in problems[1:]] == ["expected `)`", "expected `]`"]
    client.change(uri, 6, dict(range=missing, text=")]"))
    client.query(uri, "hover")
    assert client.diagnostics[uri]["diagnostics"] == problems[:1]
    client.change(uri, 7, dict(range=extra, text=""))
    client.query(uri, "hover")
    assert client.diagnostics[uri] == dict(uri=uri, version=7, diagnostics=[])
    client.close(uri)

    child = root / "child.yu"
    child.write_text("our value: int = true")
    client.open(uri, "mod child;\nsay child::value")
    client.query(uri, "hover")
    assert client.diagnostics.get(child.as_uri(), {}).get("diagnostics"), client.diagnostics
    child.write_text(broken)
    client.send("textDocument/didSave", dict(textDocument=dict(uri=uri)))
    client.query(uri, "hover")
    assert client.diagnostics[child.as_uri()]["diagnostics"] == problems
    assert client.diagnostics[uri]["diagnostics"] == []
    child.write_text("our value = 3")
    client.send("textDocument/didSave", dict(textDocument=dict(uri=uri)))
    resolved = client.query(uri, "definition", 1, 12)
    assert resolved["uri"] == child.as_uri(), resolved
    assert not client.diagnostics[child.as_uri()]["diagnostics"]
    client.open(child.as_uri(), "our value = 3")
    refs = client.references(child.as_uri(), 0, 5)
    assert len(refs) == 2 and resolved in refs, refs
    assert client.references(child.as_uri(), 0, 5, False) == [dict(uri=uri, range=span(1, 11, 16))]
    moved = "// 定義を一行移動\nour value = 3"
    client.change(child.as_uri(), 2, dict(text=moved))
    target = client.query(uri, "definition", 1, 12)
    # Do not jump to an offset in a different version of the file.
    assert target is None or target["range"] == span(1, 4, 9), target
    assert not client.references(uri, 1, 12)
    assert not client.references(child.as_uri(), 1, 5, False)
    child.write_text(moved)
    client.send("textDocument/didSave", dict(textDocument=dict(uri=child.as_uri())))
    target = client.query(uri, "definition", 1, 12)
    assert target == dict(uri=child.as_uri(), range=span(1, 4, 9)), target
    assert target in client.references(uri, 1, 12)
    client.close(child.as_uri())
    for version, fragment in enumerate(("", "va"), 2):
        client.change(uri, version, dict(text="mod child;\n" + prefix + "child::" + fragment))
        pos = width + len("child::")
        result = client.query(uri, "completion", 1, pos+len(fragment))
        assert result["items"] == [dict(label="value", textEdit=dict(
            range=span(1, pos, pos+len(fragment)), newText="value"))], result
        assert client.diagnostics[uri]["diagnostics"], client.diagnostics[uri]
    client.close(uri)

    saved_modules(client, root)
    standard_library(client, root)
    selections(client, root)
    realm_receivers(client, root)
    if cli is not None:
        pinned_receivers(client, root, cli)

    # Unsaved main buffer and an actual chapter, with a forward reference.
    main = Path("examples/yumark_packages/main.yu").resolve()
    parent = main.read_text()
    before = parent[:parent.index("walk;")]
    client.open(main.as_uri(), parent)
    pos = len(before.split("\n")[-1].encode("utf-16-le")) // 2
    target = client.query(main.as_uri(), "definition", before.count("\n"), pos)
    method = main.with_name("method.yu")
    assert target["uri"] == method.as_uri(), target
    start = target["range"]["start"]
    assert "walk" in method.read_text().splitlines()[start["line"]]
    line = before.count("\n")
    items = client.query(main.as_uri(), "completion", line, pos+1)["items"]
    assert items[0]["textEdit"] == dict(range=span(line, pos, pos+4), newText="walk"), items
    client.change(main.as_uri(), 2, dict(range=span(line, pos+1, pos+4), text=""))
    items = client.query(main.as_uri(), "completion", line, pos+1)["items"]
    assert [item["label"] for item in items] == ["walk"], items
    assert items[0]["textEdit"]["range"] == span(line, pos, pos+1)
    client.close(main.as_uri())
    article = Path("examples/yumark_article/main.yu").resolve()
    text = article.read_text()
    line = text[:text.index("\\contents()")].count("\n")
    client.open(article.as_uri(), text.replace("\\contents()", "\\conte("))
    items = client.query(article.as_uri(), "completion", line, 6)["items"]
    assert items == [dict(label="contents", textEdit=dict(
        range=span(line, 1, 6), newText="contents"))], items
    # The speculative ')' does not repair the original diagnostic.
    missing = client.diagnostics[article.as_uri()]["diagnostics"]
    assert len(missing) == 1 and missing[0]["range"] == span(line, 7, 7), missing
    client.change(article.as_uri(), 2, dict(range=span(line, 1, 6), text="contents"))
    items = client.query(article.as_uri(), "completion", line, 4)["items"]
    assert any(item["textEdit"] == dict(range=span(line, 1, 9), newText="contents")
               for item in items), items
    assert client.diagnostics[article.as_uri()]["diagnostics"][0]["range"] == span(line, 10, 10)
    client.change(article.as_uri(), 3, dict(range=span(line, 10, 10), text=")"))
    client.query(article.as_uri(), "hover")
    assert not client.diagnostics[article.as_uri()]["diagnostics"]
    prefix = "和文🦋\\proof{本文\\"
    value = prefix + "unknown()}"
    col = len(prefix.encode("utf-16-le")) // 2
    client.change(article.as_uri(), 4, dict(range=span(line, 0, 11), text=value))
    client.query(article.as_uri(), "hover")
    problems = client.diagnostics[article.as_uri()]["diagnostics"]
    assert len(problems) == 1 and problems[0]["range"] == span(line, col, col + 7), problems
    client.change(article.as_uri(), 5, dict(text=text))
    client.query(article.as_uri(), "hover")
    assert not client.diagnostics[article.as_uri()]["diagnostics"]
    hover = client.query(article.as_uri(), "hover", line, 3)
    assert "std::mark::article" in hover["contents"]["value"]
    assert "page_number_sample" in hover["contents"]["value"]
    chapter = article.with_name("introduction.yu")
    source = chapter.read_text()
    uri = chapter.as_uri()
    client.open(uri, source)
    client.query(uri, "hover")
    assert not client.diagnostics[uri]["diagnostics"], client.diagnostics[uri]
    client.change(uri, 2, dict(text=source + "\n\\unknown_command()\n"))
    client.query(uri, "hover")
    assert "unknown_command" in str(client.diagnostics[uri]), client.diagnostics[uri]
    draft = source + "\n追記。\\bib(\"rules\")\n"
    client.change(uri, 3, dict(text=draft))
    last = len(draft.splitlines()) - 1
    info = client.query(uri, "hover", last, 5)
    assert "std::mark::typeset" in info["contents"]["value"], info
    assert "bib" in [item["label"] for item in client.query(uri, "completion", last, 6)["items"]]
    assert not client.diagnostics[uri]["diagnostics"], client.diagnostics[uri]
    client.close(article.as_uri())
    client.query(uri, "hover")
    assert "emit" in str(client.diagnostics[uri]), client.diagnostics[uri]
    client.close(uri)
    bibliography(client, root, legend)
    if formulas:
        formula_paper(client, root)
    assert client.request("shutdown") is None
    client.send("exit", {})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("server", type=Path)
    parser.add_argument("--cli", type=Path, help="also check pinned library versions with this yulang binary")
    parser.add_argument("--formulas", action="store_true", help="check the 100-formula paper on a release build")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp, subprocess.Popen(
            [args.server.resolve(strict=True)], stdout=subprocess.PIPE, stdin=subprocess.PIPE,
            env=realm_env(Path(tmp)) if args.cli else None) as server:
        try:
            check(Client(server), Path(tmp), args.formulas, args.cli.resolve(strict=True) if args.cli else None)
            assert server.wait(timeout=5) == 0
        finally:
            if server.poll() is None:
                server.kill()
    print("stdio, UTF-16 edits, outline, diagnostics, definitions, hover, completion, semantic tokens and bibliography references OK")
    if args.cli:
        print("CLI pins, unsaved changes, hover and definitions after a lock update OK")
    if args.formulas:
        print("100 formulas, preamble hover, edit and undo OK")
