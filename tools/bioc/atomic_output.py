"""Publish a successful conversion without overwriting an existing file."""

from contextlib import contextmanager
import os
from pathlib import Path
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
