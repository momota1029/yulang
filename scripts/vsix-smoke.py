"""Check that the VSIX contains the tested binaries, fonts and webview."""
import hashlib
from pathlib import Path
import sys
import zipfile


def digest(stream):
    result = hashlib.sha256()
    for block in iter(lambda: stream.read(65536), b""):
        result.update(block)
    return result.digest()


bundle = Path(sys.argv[1])
exe = ".exe" if "win32-" in bundle.name else ""
binaries = {"yulang-lsp" + exe, "yumark_canvas" + exe}
required = binaries | {"extension.cjs", "panel.js", "panel.css", "fonts/HaranoAji-LICENSE.txt",
                       "fonts/STIXTwoMath-OFL.txt", "fonts/STIXTwoMath-Regular.otf",
                       "fonts/HaranoAjiMincho-Regular.otf", "fonts/HaranoAjiGothic-Medium.otf"}
with zipfile.ZipFile(bundle) as archive:
    for name in sorted(required):
        info = archive.getinfo("extension/dist/" + name)
        if name in binaries and not exe and not (info.external_attr >> 16) & 0o111:
            sys.exit(f"missing executable bit on {name}")
        with archive.open(info) as member, (Path("apps/vscode/dist") / name).open("rb") as source:
            if digest(member) != digest(source):
                sys.exit(f"unexpected content in {name}")
print("release smoke: VSIX contents ok")
