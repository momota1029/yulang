"""Check the installed server over stdio without opening a workspace."""
import json
from pathlib import Path
import subprocess
import sys


def frame(message):
    data = json.dumps({"jsonrpc": "2.0", **message}).encode()
    return f"Content-Length: {len(data)}\r\n\r\n".encode() + data


messages = [
    dict(id=1, method="initialize", params=dict(processId=None, rootUri=None, capabilities={})),
    dict(method="initialized", params={}),
    dict(method="textDocument/didOpen", params=dict(textDocument=dict(
        uri=Path("release-test.yu").resolve().as_uri(), version=1, languageId="yulang",
        text="say(missing_release_name 2)"))),
    dict(id=2, method="shutdown", params=None),
    dict(method="exit", params=None),
]
reply = subprocess.run([Path(sys.argv[1]).resolve(strict=True)], check=True, timeout=20,
                       input=b"".join(map(frame, messages)), stdout=subprocess.PIPE).stdout
responses = []
while reply:
    header, body = reply.split(b"\r\n\r\n", 1)
    size = int(header.removeprefix(b"Content-Length: "))
    responses.append(json.loads(body[:size]))
    reply = body[size:]
hello, problem, stop = responses
assert hello["id"] == 1 and hello["result"]["capabilities"]["definitionProvider"]
assert problem["method"] == "textDocument/publishDiagnostics"
assert "missing_release_name" in problem["params"]["diagnostics"][0]["message"]
assert stop["id"] == 2 and stop["result"] is None
print("release smoke: language server ok")
