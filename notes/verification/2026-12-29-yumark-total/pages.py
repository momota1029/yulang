"""Cross binary and allocator setting within each block of four fresh processes."""
import csv
import os
from pathlib import Path
import sys
import tempfile

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "2026-12-28-vm-operands"))
from fresh import sample

TASKS = ("paths", "graphics")
OPTIONS = ("default", "no_thp")
VERSIONS = ("before", "after")


def schedule():
    # Each condition appears in every position and follows each other condition once.
    for trial in range(25):
        for index, task in enumerate(TASKS):
            for offset in (0, 1, 3, 2):
                n = (offset + trial + 2 * index) % 4
                yield trial, task, OPTIONS[n // 2], VERSIONS[n % 2]


def run(root):
    assert os.sched_getaffinity(0) == {8}
    assert not any(k.startswith("MIMALLOC_") for k in os.environ)
    os.environ.update(YUMARK_FONTS=str(root / "fonts"), YUAMI_CACHE="off", YULANG_CACHE="off")
    references = {}
    for task in TASKS:
        data = (root / f"{task}-before.pdf").read_bytes()
        assert data and data == (root / f"{task}-after.pdf").read_bytes()
        references[task] = data
    with tempfile.TemporaryDirectory(dir=root) as work:
        writer = None
        for trial, task, pages, version in schedule():
            if pages == "no_thp":
                os.environ["MIMALLOC_ALLOW_THP"] = "0"
            else:
                os.environ.pop("MIMALLOC_ALLOW_THP", None)
            row = sample(root, Path(work) / "out.pdf", references[task], trial, task, version)
            row["pages"] = pages
            if writer is None:
                writer = csv.DictWriter(sys.stdout, fieldnames=list(row), lineterminator="\n")
                writer.writeheader()
            writer.writerow(row)
            sys.stdout.flush()


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve())
