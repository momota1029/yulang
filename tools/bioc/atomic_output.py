"""Publish a successful conversion without overwriting an existing file."""

import argparse
from contextlib import contextmanager
import os
from pathlib import Path
import subprocess
import sys
import tempfile


@contextmanager
def output_file(path):
    # Publish only a complete file. The final link also rejects a path
    # that another writer created after the conversion started.
    if os.path.lexists(path):
        raise FileExistsError(f"output already exists at {path}")
    with tempfile.TemporaryDirectory(dir=path.parent) as folder:
        temp = Path(folder) / "output"
        yield temp
        os.link(temp, path)


def convert(cli, program, source, destination):
    if not source.is_file():
        raise ValueError(f"expected a regular local file at {source}")
    # Keep the supplied extension even when it is the name of a symlink.
    command = [cli, "run", program, "--", source.absolute()]
    with output_file(destination) as staged:
        with staged.open("xb") as out:
            subprocess.run(command, stdin=subprocess.DEVNULL, stdout=out, check=True)
            out.flush()
            os.fsync(out.fileno())


def run_converter(program, description, output_help):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path, help=output_help)
    parser.add_argument("--cli", default="yulang", help="Yulang executable")
    args = parser.parse_args()
    try:
        convert(args.cli, program, args.source, args.destination)
    except subprocess.CalledProcessError as exc:
        return exc.returncode if exc.returncode > 0 else 1
    except (OSError, ValueError) as exc:
        print(f"{program.stem}: {exc}", file=sys.stderr)
        return 1
    return 0
