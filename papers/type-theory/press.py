"""Build the Japanese papers with the native Yumark renderer and explicit typefaces."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAPERS = {
    "inference": ("inference-ja.yu", "yulang-inference-ja.pdf"),
    "effects": ("effects-ja.yu", "yulang-effects-ja.pdf"),
    "types": ("ja.yu", "yulang-type-theory-ja.pdf"),
    "specimen": ("specimen.yu", "specimen.pdf"),
}


def font(name):
    dirs = [Path.home() / ".yulang/share/yulang/fonts"]
    if os.getenv("YUMARK_FONTS"):
        dirs.insert(0, Path(os.environ["YUMARK_FONTS"]))
    for directory in dirs:
        if (directory / name).is_file():
            return (directory / name).resolve()
    if shutil.which("kpsewhich"):
        found = subprocess.run(["kpsewhich", name], capture_output=True, text=True)
        if found.returncode == 0 and Path(found.stdout.strip()).is_file():
            return Path(found.stdout.strip()).resolve()
    raise SystemExit(f"Missing font {name}. Put it in YUMARK_FONTS or the TeX font tree.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("papers", nargs="*", help="inference, effects, types, specimen (default: all)")
    args = parser.parse_args()
    names = list(dict.fromkeys(args.papers or PAPERS))
    for name in names:
        if name not in PAPERS:
            parser.error(f"unknown paper {name}")
    cli = os.environ.get("YULANG") or ROOT / "target/release/yulang"
    executable = shutil.which(cli)
    if not executable:
        raise SystemExit("Build the CLI with cargo build --release --locked "
                         "-p yu-core --features syntax,pdf --bin yulang or set YULANG.")
    renderer = Path(executable).resolve()
    body = [font(name) for name in (
        "HaranoAjiMincho-Regular.otf", "IBMPlexMono-Text.otf", "IBMPlexSans-Medium.otf"
    )]
    env = dict(os.environ, YUMARK_FONTS=str(font("latinmodern-math.otf").parent),
               YUMARK_BODY_FONTS=os.pathsep.join(map(str, body)))
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        for name in names:
            src, pdf = PAPERS[name]
            out = Path(tmp) / pdf
            result = subprocess.run([renderer, "run", src, "-o", out], cwd=HERE, env=env)
            if result.returncode:
                raise SystemExit(f"Yumark failed to typeset {src} (exit {result.returncode}).")
        for name in names:
            pdf = PAPERS[name][1]
            (Path(tmp) / pdf).replace(HERE / pdf)
            print(pdf)


if __name__ == "__main__":
    main()
