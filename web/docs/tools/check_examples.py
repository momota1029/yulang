#!/usr/bin/env python3
"""Run every ```yuami or legacy ```yulang block in the guide pages with the 0.2.0-preview CLI.

A ```yuami block followed (after optional blank lines) by a ```text block is
checked against the program's standard output.  With --fill the text block is
rewritten with the actual output.  A ```yuami block with no following text
block must still run successfully.  Blocks fenced as ```yuami-fragment are
not run.

usage: check_examples.py --bin PATH [--fill] FILE...
"""
import argparse, re, subprocess, sys, tempfile, os

BLOCK = re.compile(r"```(?:yuami|yulang)\n(.*?)```(\n\n?```text\n(.*?)```)?", re.S)

def run(bin_, code):
    with tempfile.NamedTemporaryFile("w", suffix=".yu", delete=False) as f:
        f.write(code)
        path = f.name
    try:
        r = subprocess.run([bin_, "run", path], capture_output=True, text=True, timeout=30)
        return r.returncode, r.stdout, r.stderr.replace(path, "<example>")
    finally:
        os.unlink(path)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bin", required=True)
    ap.add_argument("--fill", action="store_true")
    ap.add_argument("files", nargs="+")
    a = ap.parse_args()
    failures = 0
    total = 0
    for name in a.files:
        src = open(name).read()
        out = []
        pos = 0
        for m in BLOCK.finditer(src):
            total += 1
            code, has_text, expected = m.group(1), m.group(2), m.group(3)
            line = src.count("\n", 0, m.start()) + 1
            code_rc, stdout, stderr = run(a.bin, code)
            if code_rc != 0:
                failures += 1
                print(f"{name}:{line}: exit {code_rc}\n{stdout}{stderr}")
            elif has_text and not a.fill and expected != stdout:
                failures += 1
                print(f"{name}:{line}: output differs\n--- expected\n{expected}--- actual\n{stdout}")
            out.append(src[pos:m.start()])
            block = src[m.start():m.start(1)] + code + "```"
            if has_text:
                block += "\n\n```text\n" + (stdout if a.fill else expected) + "```"
            out.append(block)
            pos = m.end()
        out.append(src[pos:])
        if a.fill:
            open(name, "w").write("".join(out))
    print(f"{total} examples, {failures} failures")
    sys.exit(1 if failures else 0)

main()
