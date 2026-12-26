"""Check the VSIX identity, language, binaries, fonts and webview."""
import hashlib
import json
import os
from pathlib import Path
import sys
import xml.etree.ElementTree as ET
import zipfile


def digest(stream):
    result = hashlib.sha256()
    for block in iter(lambda: stream.read(65536), b""):
        result.update(block)
    return result.digest()


bundle = Path(sys.argv[1])
exe = ".exe" if "win32-" in bundle.name else ""
binaries = {"yulang-lsp" + exe, "yulang-dap" + exe, "yumark_canvas" + exe}
required = binaries | {"extension.cjs", "panel.js", "panel.css", "fonts/HaranoAji-LICENSE.txt",
                       "fonts/LatinModernMath-LICENSE.txt", "fonts/latinmodern-math.otf",
                       "fonts/HaranoAjiMincho-Regular.otf", "fonts/HaranoAjiGothic-Medium.otf"}
roman = {"lmroman10-regular.otf", "lmroman10-bold.otf", "lmroman8-regular.otf",
         "lmromancaps10-regular.otf", "lmroman7-regular.otf"}
if os.environ.get("YUMARK_BUNDLE_NATIVE_FONTS") == "1":
    names = Path("scripts/release/tex-fonts.txt").read_text().splitlines()
    required.update("fonts/" + name for name in names)
source = os.environ.get("YUMARK_FONTS")
if (source and all((Path(source) / name).is_file() for name in roman)
        or any((Path("apps/vscode/dist/fonts") / name).exists() for name in roman)):
    required.add("fonts/LatinModern-LICENSE.txt")
    required.update("fonts/" + name for name in roman)
with zipfile.ZipFile(bundle) as archive:
    package = json.loads(archive.read("extension/package.json"))
    identity = ET.fromstring(archive.read("extension.vsixmanifest")).find(".//{*}Identity")
    if identity is None:
        sys.exit("VSIX identity missing")
    name = "yulang-yumark"
    if package["name"] != name or package["publisher"] != "momota1029":
        sys.exit("unexpected VS Code extension ID")
    for field, key in [("Id", "name"), ("Publisher", "publisher"), ("Version", "version")]:
        if identity.get(field) != package[key]:
            sys.exit(f"VSIX {field} differs from package.json")
    if bundle.name != f"{name}-{identity.get('TargetPlatform')}-{package['version']}.vsix":
        sys.exit("VSIX filename differs from its manifest")
    contributions = package["contributes"]
    if not any(lang["id"] == name and ".yu" in lang["extensions"] for lang in contributions["languages"]):
        sys.exit("missing Yulang and Yumark language registration for .yu")
    if f"[{name}]" not in contributions["configurationDefaults"]:
        sys.exit("missing language-specific defaults")
    debugger, = [d for d in contributions["debuggers"] if d["type"] == name]
    target = debugger["windows"] if exe else debugger
    if target["program"] != "./dist/yulang-dap" + exe or {"language": name} not in contributions["breakpoints"]:
        sys.exit("unexpected Yulang debug adapter registration")
    for name in sorted(required):
        info = archive.getinfo("extension/dist/" + name)
        if name in binaries and not exe and not (info.external_attr >> 16) & 0o111:
            sys.exit(f"missing executable bit on {name}")
        with archive.open(info) as member, (Path("apps/vscode/dist") / name).open("rb") as source:
            if digest(member) != digest(source):
                sys.exit(f"unexpected content in {name}")
print("release smoke: VSIX contents ok")
