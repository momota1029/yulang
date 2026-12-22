"""Exercise the installed server over stdio and optionally its paired CLI."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def frame(message):
    data = json.dumps({"jsonrpc": "2.0", **message}).encode()
    return f"Content-Length: {len(data)}\r\n\r\n".encode() + data


def inspect(path, text, env=None, *, change=None, save=False):
    messages = [
        dict(id=1, method="initialize", params=dict(processId=None, rootUri=None, capabilities={})),
        dict(method="initialized", params={}),
        dict(method="textDocument/didOpen", params=dict(textDocument=dict(
            uri=path.as_uri(), version=1, languageId="yulang", text=text))),
    ]
    if change is not None:
        messages.append(dict(method="textDocument/didChange", params=dict(
            textDocument=dict(uri=path.as_uri(), version=2), contentChanges=[dict(text=change)])))
    if save:
        messages.append(dict(method="textDocument/didSave", params=dict(
            textDocument=dict(uri=path.as_uri()))))
    messages.extend([dict(id=2, method="shutdown", params=None), dict(method="exit", params=None)])
    reply = subprocess.run([Path(sys.argv[1]).resolve(strict=True)], check=True, timeout=30,
                           env=env, input=b"".join(map(frame, messages)), stdout=subprocess.PIPE).stdout
    responses = []
    while reply:
        header, body = reply.split(b"\r\n\r\n", 1)
        size = int(header.removeprefix(b"Content-Length: "))
        responses.append(json.loads(body[:size]))
        reply = body[size:]
    hello, *problems, stop = responses
    assert hello["id"] == 1 and hello["result"]["capabilities"]["definitionProvider"]
    assert len(problems) == (1 if change is None else 2), responses
    assert all(p["method"] == "textDocument/publishDiagnostics" for p in problems)
    assert stop["id"] == 2 and stop["result"] is None
    return [d for p in problems for d in p["params"]["diagnostics"]]


def handoff(cli, root):
    cache = root / "home"
    cache.mkdir(mode=0o700)
    env = dict(os.environ, XDG_CACHE_HOME=str(cache), HOME=str(cache), LOCALAPPDATA=str(cache))
    env.pop("YULANG_CACHE", None)
    entry = root / "main.yu"
    # The editor's URI may use a different drive letter case from the
    # shell's working directory. The CLI below opens a relative path.
    if sys.platform == "win32" and len(entry.drive) == 2:
        entry = Path(entry.drive.swapcase() + str(entry)[2:])
    child = root / "values.yu"
    source = "use mod values::*\nsay: bump 41\n"
    entry.write_bytes(source.encode())
    child.write_bytes(b"pub bump x = x + 1\n")

    # An otherwise valid, unsaved buffer must not publish a generation.
    assert not inspect(entry, source.replace("41", "43"), env)
    assert not list(cache.rglob("*.yuc"))
    assert not inspect(entry, source, dict(env, YULANG_CACHE="off"))
    assert not list(cache.rglob("*.yuc"))
    assert not inspect(entry, source, env)
    image, = cache.rglob("*.yuc")
    os.utime(image, (1000000000, 1000000000))
    version = image.stat().st_mtime_ns

    def run():
        result = subprocess.run([cli, "run", entry.name], cwd=root, capture_output=True,
                                check=True, timeout=30, env=env, text=True)
        assert not result.stderr, result.stderr
        return result.stdout

    assert run() == "42\n"
    assert image.stat().st_mtime_ns == version, "CLI replaced the language server's image"
    child.write_bytes(b"pub bump x = x + 2\n")
    assert run() == "43\n"
    assert image.stat().st_mtime_ns != version, "CLI did not replace the stale image"

    # A didChange that happens to match disk still needs a save notification.
    edited = source.replace("41", "42")
    entry.write_bytes(edited.encode())
    os.utime(image, (1000000000, 1000000000))
    assert not inspect(entry, source, env, change=edited)
    assert image.stat().st_mtime_ns == version
    assert not inspect(entry, source, env, change=edited, save=True)
    assert image.stat().st_mtime_ns != version
    os.utime(image, (1000000000, 1000000000))
    assert run() == "44\n"
    assert image.stat().st_mtime_ns == version, "CLI replaced the saved revision"


if not __debug__:
    raise SystemExit("The smoke checks require Python assertions")
diagnostics = inspect(Path("release-test.yu").resolve(), "say(missing_release_name 2)")
assert "missing_release_name" in diagnostics[0]["message"]
print("release smoke: language server ok")
if len(sys.argv) > 2:
    with tempfile.TemporaryDirectory() as temporary:
        handoff(Path(sys.argv[2]).resolve(strict=True), Path(temporary).resolve())
    print("release smoke: saved module handoff ok")
