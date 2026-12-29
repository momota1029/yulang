"""Check the boundary and scaling with the same predicate and annotations."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from copies import report, run
from probe import write


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        with TemporaryDirectory() as folder:
            run(Path(folder), list(map(Path, sys.argv[1:3])),
                ["257", "258", "1000", "2500", "10000"],
                lambda folder, name: write(folder, "pick", int(name)))
