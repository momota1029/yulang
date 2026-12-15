"""Build the same balanced document as scale.py with rustc, outside Cargo."""
import argparse
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

COMMON = """
struct Html;
struct Md;
trait Render<F> { fn render(&self, format: F) -> String; }
fn html(s: &str) -> String { "<p>".to_owned() + s + "</p>" }
fn md(s: &str) -> String { s.to_owned() }
fn join(x: String, y: String) -> String { x + &y }
"""

NODE = """
struct Leaf(&'static str);
struct Group<A, B>(A, B);
impl Render<Html> for Leaf { fn render(&self, _: Html) -> String { html(self.0) } }
impl Render<Md> for Leaf { fn render(&self, _: Md) -> String { md(self.0) } }
impl<A: Render<Html>, B: Render<Html>> Render<Html> for Group<A, B> {
    fn render(&self, _: Html) -> String { join(self.0.render(Html), self.1.render(Html)) }
}
impl<A: Render<Md>, B: Render<Md>> Render<Md> for Group<A, B> {
    fn render(&self, _: Md) -> String { join(self.0.render(Md), self.1.render(Md)) }
}
fn doc() -> impl Render<Html> + Render<Md> {
"""

ENTRY = """
struct Document;
struct Alg { text: fn(&str) -> String, join: fn(String, String) -> String }
impl Render<Html> for Document {
    fn render(&self, _: Html) -> String { doc(Alg { text: html, join }) }
}
impl Render<Md> for Document {
    fn render(&self, _: Md) -> String { doc(Alg { text: md, join }) }
}
fn doc(alg: Alg) -> String {
"""


def source(mode, n):
    lines = []
    entry = mode != "node"
    chunks = []

    def node(start, count, split=True):
        if split and mode == "chunk" and count == 256:
            name = f"part{len(chunks)}"
            chunks.append(f"fn {name}(alg: &Alg) -> String {{\n{body(start, count, False)}\n}}\n")
            expr = f"{name}(&alg)"
        elif count == 1:
            expr = f'(alg.text)("{start}")' if entry else f'Leaf("{start}")'
        else:
            half = count // 2
            a, b = node(start, half), node(start + half, half)
            expr = f"(alg.join)({a}, {b})" if entry else f"Group({a}, {b})"
        name = f"n{len(lines)}"
        lines.append(f"    let {name} = {expr};")
        return name

    def body(start, count, split=True):
        first = len(lines)
        root = node(start, count, split)
        text = "\n".join(lines[first:]) + "\n    " + root
        del lines[first:]
        return text

    text = body(0, n)
    tree = "Document" if entry else "doc()"
    return (COMMON + (ENTRY if entry else NODE) + text
            + "\n}\n" + "".join(chunks) + "fn main() {\n    let tree = " + tree
            + ';\n    println!("{}", tree.render(Html));\n'
            + '    println!("{}", tree.render(Md));\n}\n')


def compile_one(rustc, phase, folder):
    args = [rustc, "--edition=2024", "-Copt-level=0", "--emit=" + phase, "doc.rs"]
    start = time.monotonic_ns()
    with subprocess.Popen(args, cwd=folder) as child:
        while True:
            pid, status, usage = os.wait4(child.pid, os.WNOHANG)
            elapsed = time.monotonic_ns() - start
            if pid:
                child.returncode = os.waitstatus_to_exitcode(status)
                return elapsed, usage.ru_maxrss, "ok" if not child.returncode else "error"
            if elapsed > 15_000_000_000:
                child.kill()
                return elapsed, None, "timeout"
            try:
                stat = Path(f"/proc/{child.pid}/statm").read_text().split()
                if stat and int(stat[1]) * os.sysconf("SC_PAGE_SIZE") > 1536 * 1024**2:
                    child.kill()
                    return elapsed, None, "rss-limit"
            except FileNotFoundError:
                pass
            time.sleep(0.005)


def series(folder, max_power, rounds, modes):
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["mode", "leaves", "phase", "round", "ns", "peak_kib", "status"])
    rustc = subprocess.check_output(["rustup", "which", "rustc"], text=True).strip()
    stopped = set()
    for power in range(7, max_power + 1):
        n = 2 ** power
        expected = ("".join(f"<p>{i}</p>" for i in range(n)) + "\n"
                    + "".join(map(str, range(n))) + "\n").encode()
        for i in range(rounds):
            for mode in modes[::1 if i % 2 == 0 else -1]:
                (folder / "doc.rs").write_text(source(mode, n))
                for phase in ("metadata", "link"):
                    if (mode, phase) in stopped:
                        continue
                    elapsed, peak, status = compile_one(rustc, phase, folder)
                    if status != "ok":
                        stopped.add((mode, phase))
                    elif phase == "link":
                        out = subprocess.check_output([folder / "doc"], timeout=5)
                        if out != expected:
                            raise ValueError((mode, n, i))
                    writer.writerow([mode, n, phase, i, elapsed, peak, status])
                    sys.stdout.flush()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-power", type=int, choices=range(7, 16), default=15)
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--modes", nargs="+", choices=("node", "entry", "chunk"),
                        default=["node", "entry"])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        series(Path(directory), args.max_power, args.rounds, args.modes)
