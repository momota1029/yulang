"""Check all four release artifacts before publishing any VS Code preview."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import xml.etree.ElementTree as ET
import zipfile

ROOT = Path(__file__).resolve().parents[1] / "apps/vscode"
TARGETS = {
    "x86_64-unknown-linux-gnu": "linux-x64",
    "x86_64-pc-windows-msvc": "win32-x64",
    "aarch64-apple-darwin": "darwin-arm64",
    "x86_64-apple-darwin": "darwin-x64",
}


def packages(directory, version):
    manifest = json.loads((ROOT / "package.json").read_bytes())
    if (manifest["publisher"], manifest["name"], manifest["version"]) != (
        "momota1029", "yulang-yumark", version
    ):
        raise SystemExit("Expected momota1029.yulang-yumark at the requested version")
    files = []
    for target, platform in TARGETS.items():
        path = directory / f"yulang-{target}" / f"yulang-yumark-{platform}-{version}.vsix"
        if not path.is_file():
            raise SystemExit(f"Missing tested package: {path}")
        with zipfile.ZipFile(path) as archive:
            if archive.testzip() or json.loads(archive.read("extension/package.json")) != manifest:
                raise SystemExit(f"Damaged package or mismatched package.json: {path}")
            xml = ET.fromstring(archive.read("extension.vsixmanifest"))
            identity = xml.find(".//{*}Identity")
            if identity is None or identity.get("TargetPlatform") != platform:
                raise SystemExit(f"Wrong platform: {path}")
            if not any(prop.get("Id") == "Microsoft.VisualStudio.Code.PreRelease"
                       and prop.get("Value") == "true" for prop in xml.iter()):
                raise SystemExit(f"Not a pre-release: {path}")
        print(hashlib.sha256(path.read_bytes()).hexdigest(), path.name, flush=True)
        files.append(path.resolve())
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("version")
    parser.add_argument("--publish", action="store_true", help="upload via GitHub Actions OIDC")
    args = parser.parse_args()
    files = packages(args.directory, args.version)
    if args.publish:
        # A retry after an interrupted upload can finish the remaining platforms.
        subprocess.run(["node", "node_modules/@vscode/vsce/vsce", "publish", "--oidc",
                        "--pre-release", "--skip-duplicate", "--packagePath", *files],
                       cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
