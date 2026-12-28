#!/usr/bin/env python3
"""Build a platform-independent package for Neovim's built-in package loader."""
from pathlib import Path
import re
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent.parent
PLUGIN = ROOT / "apps/neovim"


def build(output: Path):
    names = {name: ROOT / name for name in ("LICENSE-APACHE", "LICENSE-MIT")}
    names["README.md"] = PLUGIN / "README.md"
    for directory, suffix in [("lua", ".lua"), ("lsp", ".lua"), ("plugin", ".lua"), ("doc", ".txt")]:
        for file in (PLUGIN / directory).rglob("*" + suffix):
            assert file.is_file() and not file.is_symlink()
            names[file.relative_to(PLUGIN).as_posix()] = file
    required = {"lua/yumark/init.lua", "plugin/yumark.lua", "lsp/yulang.lua", "lsp/yuami.lua", "doc/yumark.txt"}
    if not required <= names.keys():
        raise SystemExit(f"Missing Neovim sources: {required - names.keys()}")
    output.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(output, "w") as archive:
        tags = sorted(re.findall(r"\*([^*\s]+)\*", names["doc/yumark.txt"].read_text(encoding="utf-8")))
        contents = {name: path.read_bytes() for name, path in names.items()}
        contents["doc/tags"] = "".join(f"{tag}\tyumark.txt\t/*{tag}*\n" for tag in tags).encode()
        for name, body in sorted(contents.items()):
            entry = ZipInfo(f"yumark.nvim/{name}", date_time=(1980, 1, 1, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, body, compress_type=ZIP_DEFLATED, compresslevel=9)
    print(f"{output} ({len(contents)} files)")


if __name__ == "__main__":
    build(ROOT / "dist/yulang-yumark-neovim.zip")
