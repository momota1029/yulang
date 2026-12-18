"""Link one census binary to an existing release build without changing the compiler."""
from pathlib import Path
import subprocess
import sys


def compile_probe(build, source, target, crates, *, cfg=(), previous=None):
    release = build / "release"
    dirs = [release / "deps", *release.glob("build/*/*/out")]
    args = ["rustc", "--edition=2024", "-O"]
    for name in cfg:
        args.extend(["--cfg", name])
    for directory in dirs:
        args.extend(["-L", f"dependency={directory}"])
    if previous is not None:
        # Both versions must share the very same dependency artifacts.
        # Cargo leaves both hashed core libraries in the target directory.
        args.extend(["--cfg", "paired", "--extern", f"previous={previous}"])
    for crate in crates:
        if previous is not None and crate == "yu_core":
            libs = [release / "libyu_core.rlib"]
        else:
            libs = [lib for d in dirs for lib in d.glob(f"lib{crate}-*.rlib")]
        if len(libs) != 1 or not libs[0].is_file():
            raise ValueError(f"need one release artifact for {crate}: {libs}")
        args.extend(["--extern", f"{crate}={libs[0]}"])
    subprocess.run([*args, Path(__file__).with_name(source), "-o", target], check=True)


if __name__ == "__main__":
    build, target = sys.argv[1:]
    compile_probe(Path(build), "runtime.rs", target, ["yu_core", "serde_json"])
