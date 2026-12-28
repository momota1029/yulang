"""Use the same input images and the same Rowan for the different stack operations."""
from pathlib import Path
import re
import shutil
import sys


def versions(before):
    yield "before", before
    old = """            let children = stack.drain(stack.len() - n..).map(|id| table[id].clone());
            GreenNode::new(kind, children).into()"""
    new = """            let start = stack.len() - n;
            let children = stack[start..].iter().map(|&id| table[id].clone());
            let node = GreenNode::new(kind, children);
            stack.truncate(start);
            node.into()"""
    assert before.count(old) == 1
    sliced = before.replace(old, new)
    yield "slice", sliced

    def reserve(text):
        return text.replace("= Vec::new();", "= Vec::with_capacity(image.len() / 6);", 1).replace(
            "let mut stack = Vec::new();", "let mut stack = Vec::with_capacity(32);")

    yield "room", reserve(sliced)
    direct = before.replace("stack.push(n);", "stack.push(table[n].clone());").replace(
        "stack.push(table.len());", "stack.push(element.clone());").replace(
        "let element = if tag", "let element: NodeOrToken<GreenNode, GreenToken> = if tag").replace(
        "table.pop().unwrap()", "stack.pop().unwrap()").replace(
        ".map(|id| table[id].clone())", "")
    yield "direct", reserve(direct)


def prepare(source, output):
    core = source / "crates/yu-core"
    original = (core / "src/effect/nominal/syntax/prelude/packed.rs").read_text()
    names = {"Prelude": "prelude.yu", "Testing": "testing.yu"}
    for stem in ("mark", "module"):
        text = (core / "build" / (stem + "_sources.rs")).read_text()
        prefix = re.search(r"scripts!\s*\{\s*(\w+);", text)[1]
        for k, file in re.findall(r'(\w+)\s*=>\s*"([^"]+)"', text):
            names[prefix + "-" + k] = file
    (output / "files.tsv").write_text("".join(
        f"{key}\t{file}\n" for key, file in sorted(names.items())))
    (output / "Cargo.toml").write_text("""[package]
name = "restore_probe"
version = "0.0.0"
edition = "2024"
publish = false

[dependencies]
mimalloc = "=0.1.52"
rowan = "=0.15.17"

[workspace]
""")
    code = output / "src"
    code.mkdir()
    for name, variant in versions(original):
        (output / (name + ".rs")).write_text(variant)
        kernel = variant[variant.index("pub(super) fn restore"):variant.index("#[test]")]
        (code / (name + ".rs")).write_text("#[inline(never)]\n" + kernel)
    shutil.copyfile(Path(__file__).with_name("probe.rs"), code / "main.rs")


if __name__ == "__main__":
    prepare(*map(Path, sys.argv[1:]))
