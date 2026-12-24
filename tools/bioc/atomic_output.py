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


def convert(cli, program, source, destination, *additional):
    inputs = (source, *additional)
    for path in inputs:
        if not path.is_file():
            raise ValueError(f"expected a regular local file at {path}")
    # Keep the supplied extension even when it is the name of a symlink.
    command = [cli, "run", program, "--", *(path.absolute() for path in inputs)]
    with output_file(destination) as staged:
        with staged.open("xb") as out:
            subprocess.run(command, stdin=subprocess.DEVNULL, stdout=out, check=True)
            out.flush()
            os.fsync(out.fileno())


def run_converter(program, description, output_help, *, mate_program=None):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path, help=output_help)
    parser.add_argument("--cli", default="yulang", help="Yulang executable")
    if mate_program is not None:
        parser.add_argument(
            "--mate", type=Path, metavar="R2",
            help="interleave R2 with the R1 source (plain or gzip FASTQ with explicit mate labels)",
        )
    args = parser.parse_args()
    try:
        if mate_program is not None and args.mate is not None:
            convert(args.cli, mate_program, args.source, args.destination, args.mate)
        else:
            convert(args.cli, program, args.source, args.destination)
    except subprocess.CalledProcessError as exc:
        return exc.returncode if exc.returncode > 0 else 1
    except (OSError, ValueError) as exc:
        print(f"{program.stem}: {exc}", file=sys.stderr)
        return 1
    return 0
