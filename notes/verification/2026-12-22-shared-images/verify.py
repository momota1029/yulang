"""Linux. Compare the previous CLI and stdio server with saved programs."""
import argparse
from collections import Counter
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from measure import Server, files


def execute(build, path, store):
    result = subprocess.run([build / "cli", "run", path], capture_output=True, timeout=120,
                            env=dict(os.environ, XDG_CACHE_HOME=str(store)))
    assert result.returncode in (0, 1), (path, result.returncode, result.stderr[:250])
    return result.returncode, result.stdout, result.stderr


def unchanged(build, path, store, expected):
    initial = files(store)
    assert len(initial) == 1, (path, initial)
    assert execute(build, path, store) == expected, path
    assert files(store) == initial, ("replaced", path)


def suite(before, after, root, groups):
    with TemporaryDirectory() as temporary:
        base = Path(temporary)
        cli, ls = base / "cli", base / "ls"
        os.environ["XDG_CACHE_HOME"] = str(ls)
        with Server(after / "yulang-lsp") as server:
            for name in groups:
                if name == "examples":
                    sources = sorted(Path("examples/stats").glob("*.yu"))
                elif name == "user":
                    sources = sorted((root / name).glob("disk_*.yu")) + [root / name / "wrapper.yu"]
                else:
                    sources = sorted((root / name).rglob("*.yu"))
                assert sources, name
                counts = Counter()
                for path in sources:
                    path = path.resolve()
                    for store in (cli, ls):
                        if store.exists():
                            shutil.rmtree(store)
                    expected = execute(before, path, base / "old")
                    counts["failure" if expected[0] else "success"] += 1
                    assert execute(after, path, cli) == expected, ("first", path)
                    produced = bool(files(cli))
                    if produced:
                        unchanged(after, path, cli, expected)
                        counts["cli"] += 1
                    text = path.read_bytes().decode()
                    server.edit(path, "didOpen", text=text)
                    server.edit(path, "didClose")
                    if files(ls):
                        unchanged(after, path, ls, expected)
                        counts["open"] += 1
                    assert produced == bool(files(ls)), ("open eligibility", path, produced)
                    # Start from a different buffer. The text in the final
                    # change already matches disk, but still needs didSave.
                    if ls.exists():
                        shutil.rmtree(ls)
                    server.edit(path, "didOpen", text="say: 1\n// unsaved\n")
                    server.edit(path, "didChange", 2, text)
                    assert not files(ls), ("didChange", path)
                    server.edit(path, "didSave", 2)
                    server.edit(path, "didClose")
                    if files(ls):
                        unchanged(after, path, ls, expected)
                        counts["save"] += 1
                    assert produced == bool(files(ls)), ("save eligibility", path, produced)
                print(name, len(sources), dict(counts), flush=True)


def transitions(before, after):
    with TemporaryDirectory() as temporary:
        root = Path(temporary)
        path, lib = root / "app.yu", root / "values.yu"
        cache = root / "ls"
        os.environ["XDG_CACHE_HOME"] = str(cache)
        original = "use mod values::*\nsay: bump 41\n"
        changed = original.replace("41", "42")
        definitions = "pub bump x = x+1\n"
        path.write_text(original)
        lib.write_text(definitions)
        with Server(before / "yulang-lsp") as a, Server(after / "yulang-lsp") as b:
            def compare(method, version, text=None, error=False):
                events = [s.edit(path, method, version, text) for s in (a, b)]
                assert events[0] == events[1], (method, version, events)
                assert any(m["params"]["diagnostics"] for m in events[0]) == error, events

            compare("didOpen", 1, original)
            initial = files(cache)
            assert len(initial) == 1
            compare("didChange", 2, changed)
            compare("didSave", 2)  # buffer still differs from disk
            assert files(cache) == initial
            compare("didChange", 3, changed)
            path.write_text(changed)
            lib.write_text(definitions + "my unused(x:int):int = x + false\n")
            compare("didSave", 3, error=True)
            assert files(cache) == initial
            error = execute(before, path, root / "old")
            assert error[0] == 1 and error[1] == b""
            unchanged(after, path, cache, error)
            lib.write_text(definitions)
            compare("didChange", 4, changed)
            lib.write_text(definitions.replace("+1", "+2"))
            compare("didSave", 4)
            assert files(cache) != initial
            unchanged(after, path, cache, (0, b"44\n", b""))
            initial = files(cache)
            compare("didChange", 5, original)
            path.write_text(original)
            shadow = root / "app/values.yu"
            shadow.parent.mkdir()
            shadow.write_text(definitions)
            compare("didSave", 5, error=True)
            assert files(cache) == initial
            shadow.unlink()
            compare("didChange", 6, original)
            compare("didSave", 6)
            assert files(cache) != initial
            unchanged(after, path, cache, (0, b"43\n", b""))
            # A linked value can have a nullfix spelling. The previous
            # compiler mishandled this use. Check the lexical value directly.
            initial = files(cache)
            shadowed = "use mod values::*\nsay: (last, read 4)\n"
            lib.write_text("pub last = 7\npub read x = x+last\n")
            compare("didChange", 7, shadowed)
            assert files(cache) == initial
            path.write_text(shadowed)
            compare("didSave", 7)
            assert files(cache) != initial
            unchanged(after, path, cache, (0, b"(7, 11)\n", b""))
            compare("didClose", 7)
        print("save transitions ok", flush=True)


def incremental(before, after):
    """Send a UTF-16 range edit in a CRLF buffer, including a surrogate pair."""
    with TemporaryDirectory() as temporary:
        root = Path(temporary)
        cache = root / "cache"
        os.environ["XDG_CACHE_HOME"] = str(cache)
        path = root / "原稿 と % + #" / "測定 #1.yu"
        path.parent.mkdir()
        prefix = 'say ("📖 集計", [2,3,'
        text = 'use std::stats::methods::*\r\n' + prefix + '4].mean)\r\n'
        path.write_bytes(text.encode())
        start = len(prefix.encode("utf-16-le")) // 2
        change = {"range": {"start": {"line": 1, "character": start},
                            "end": {"line": 1, "character": start + 1}}, "text": "7"}
        with Server(before / "yulang-lsp") as a, Server(after / "yulang-lsp") as b:
            def pair(method, version, content=None):
                messages = [s.edit(path, method, version, content) for s in (a, b)]
                assert messages[0] == messages[1], (method, messages)
                assert not any(m["params"]["diagnostics"] for m in messages[0])

            pair("didOpen", 1, text)
            unchanged(after, path, cache, (0, "(📖 集計, 3.0)\n".encode(), b""))
            initial = files(cache)
            pair("didChange", 2, change)
            assert files(cache) == initial
            path.write_bytes(text.replace("4]", "7]").encode())
            pair("didSave", 2)
            assert files(cache) != initial
            expected = (0, "(📖 集計, 4.0)\n".encode(), b"")
            assert execute(before, path, root / "old") == expected
            unchanged(after, path, cache, expected)
            pair("didClose", 2)
        print("incremental save ok", flush=True)


if __name__ == "__main__":
    if not __debug__ or sys.platform != "linux" or os.environ.get("YULANG_CACHE") == "off":
        raise SystemExit("Use Linux with assertions and the default cache enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("root", type=Path)
    parser.add_argument("groups", nargs="*")
    args = parser.parse_args()
    transitions(args.before, args.after)
    incremental(args.before, args.after)
    if args.groups:
        suite(args.before, args.after, args.root, args.groups)
