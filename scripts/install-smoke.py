"""Install a built archive through the same default selection as the README."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


# Only replace the two network operations. Check the selected URL before
# handing the installer its archive and checksum.
SHELL = r"""
curl() {
  case "$2" in
    -H) cat "$TRIAL_LIST" ;;
    "$TRIAL_URL/$TRIAL_NAME") cp "$TRIAL_ARCHIVE" "$4" ;;
    "$TRIAL_URL/SHA256SUMS") cp "$TRIAL_SUMS" "$4" ;;
    *) echo "unexpected URL $2" >&2; return 1 ;;
  esac
}
. "$TRIAL_SCRIPT"
"""

POWERSHELL = r"""
$ErrorActionPreference = "Stop"
function Invoke-RestMethod {
    $releases = Get-Content -Raw -LiteralPath $env:TRIAL_LIST | ConvertFrom-Json
    return ,$releases
}
function Invoke-WebRequest {
    param([string]$Uri, [string]$OutFile)
    if ($Uri -eq "$env:TRIAL_URL/$env:TRIAL_NAME") {
        Copy-Item -LiteralPath $env:TRIAL_ARCHIVE -Destination $OutFile
    } elseif ($Uri -eq "$env:TRIAL_URL/SHA256SUMS") {
        Copy-Item -LiteralPath $env:TRIAL_SUMS -Destination $OutFile
    } else {
        throw "unexpected URL $Uri"
    }
}
& $env:TRIAL_SCRIPT -NoModifyPath
"""


def check(archive, root):
    repo, selected = "example/yulang", "v0.2.0-preview.123"
    releases = [
        dict(tag_name="v0.2.0-draft", author=dict(draft=False), draft=True),
        dict(tag_name="v0.1.1", draft=False, body='[{"tag_name":"nested","draft":false}]'),
        dict(draft=False, assets=[dict(name='[]{} \\" ,', tag_name="asset")],
             tag_name=selected, prerelease=True),
        dict(tag_name="v0.2.0-older", draft=False),
    ]
    metadata, sums = root / "list.json", root / "SHA256SUMS"
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    sums.write_text(f"{digest}  {archive.name}\n", encoding="ascii")
    windows = sys.platform == "win32"
    script = Path(__file__).with_name("install.ps1" if windows else "install.sh").resolve()
    command = (["pwsh", "-NoProfile", "-NonInteractive", "-Command", POWERSHELL]
               if windows else ["sh", "-eu", "-c", SHELL])
    for indent in (None, 2):
        metadata.write_text(json.dumps(releases, indent=indent, separators=(",", ":")))
        prefix = root / f"install-{indent}"
        env = dict(os.environ, YULANG_VERSION="latest", YULANG_INSTALL_DIR=str(prefix),
                   YULANG_INSTALL_REPO=repo, YULANG_NO_MODIFY_PATH="1", YULANG_RELEASE_BASE_URL="",
                   YULANG_SKIP_CHECKSUM="0", TRIAL_SCRIPT=str(script), TRIAL_LIST=str(metadata),
                   TRIAL_URL=f"https://github.com/{repo}/releases/download/{selected}",
                   TRIAL_NAME=archive.name, TRIAL_ARCHIVE=str(archive), TRIAL_SUMS=str(sums))
        subprocess.run(command, cwd=root, env=env, check=True, stdout=subprocess.PIPE, timeout=120)
        for name in ("yulang", "yulang-lsp", "yulang-dap"):
            binary = prefix / "bin" / (name + ".exe" if windows else name)
            if not binary.is_file():
                raise RuntimeError(f"missing {name} after default installation")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(sys.argv[1]).resolve(strict=True), Path(directory))
    print("release smoke: compact and formatted release lists selected the preview")
