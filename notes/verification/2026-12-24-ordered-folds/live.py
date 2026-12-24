"""Measure the Rust heap between statistics edits on a private copy of the LS."""
import argparse
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import tomllib


def build(args):
    target = Path(os.environ["CARGO_TARGET_DIR"]) / "release"
    libs = {}
    for line in args.cargo.read_text().splitlines():
        artifact = json.loads(line)
        if artifact["reason"] == "compiler-artifact":
            name = artifact["target"]["name"]
            if name in ("yu_core", "serde_json", "lsp_types"):
                lib, = [p for p in artifact["filenames"] if p.endswith(".rlib")]
                libs[name] = lib
    if len(libs) != 3:
        raise ValueError(f"Missing language server dependencies in {args.cargo}")

    app = Path("apps/yulang-lsp")
    version = tomllib.loads((app / "Cargo.toml").read_text())["package"]["version"]
    with tempfile.TemporaryDirectory() as work:
        src = Path(work) / "src"
        shutil.copytree(app / "src", src)
        shutil.copyfile(Path(__file__).with_name("live.rs"), src / "live.rs")
        path = src / "main.rs"
        source = path.read_text()
        for key, metered in [
            ("mod workspace;", "mod workspace;\nmod live;"),
            ('if method == "exit" {', 'live::after_message(method);\n        if method == "exit" {'),
            ("let mut length = None;", "live::before_read();\n    let mut length = None;"),
        ]:
            if source.count(key) != 1:
                raise ValueError(f"Expected one site for {key}")
            source = source.replace(key, metered)
        path.write_text(source)
        command = ["rustc", "--edition", "2024", "-O", path, "-o", args.output]
        for p in [target / "deps", *target.glob("build/*/*/out")]:
            if p.is_dir():
                command.extend(["-L", f"dependency={p}"])
        for name, lib in libs.items():
            command.extend(["--extern", f"{name}={lib}"])
        env = dict(os.environ, CARGO_PKG_VERSION=version, LS_BUILD=args.label)
        subprocess.run(command, env=env, check=True)


def report(args):
    readings = {"before": [], "current": []}
    for line in args.log.read_text().splitlines():
        label, live, peak = line.split()
        if not 0 < int(live) <= int(peak):
            raise ValueError(line)
        readings[label].append((int(live), int(peak)))
    start = 0
    for group in ("guide", "batches"):
        paths = sorted((args.inputs / group).glob("*.yu"))
        if not paths:
            raise ValueError(f"No inputs for {group}")
        end = start + 3 * len(paths)
        for label, samples in readings.items():
            live, peaks = zip(*samples[start:end])
            print(group, label, "MiB live median/max, peak median/max",
                  *(f"{v / 2**20:.2f}" for v in (
                      statistics.median(live), max(live), statistics.median(peaks), max(peaks))))
        start = end
    if any(len(seq) != start for seq in readings.values()):
        raise ValueError(f"Expected {start} snapshots per build")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(required=True)
    compile_ls = modes.add_parser("build")
    compile_ls.set_defaults(action=build)
    compile_ls.add_argument("cargo", type=Path, help="Cargo JSON messages from building yulang-lsp")
    compile_ls.add_argument("label", choices=("before", "current"))
    compile_ls.add_argument("output", type=Path)
    check = modes.add_parser("report")
    check.set_defaults(action=report)
    check.add_argument("inputs", type=Path)
    check.add_argument("log", type=Path)
    arguments = parser.parse_args()
    arguments.action(arguments)
