"""Compare exit codes and complete byte streams on the same input paths."""
from collections import Counter
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tools/census"))
from check_types_census import extract


def invoke(binary, args, path):
    result = subprocess.run(
        [binary, *args, path], stdin=subprocess.DEVNULL, capture_output=True, timeout=30
    )
    return result.returncode, result.stdout, result.stderr


def compare(old, new, inputs, args):
    counts = Counter()
    for path in inputs:
        expected = invoke(old, args, path)
        actual = invoke(new, args, path)
        if actual != expected:
            raise ValueError(f"{path}: {actual!r} != {expected!r}")
        counts[actual[0]] += 1
    print(args, len(inputs), counts, flush=True)


def main(old, new):
    os.chdir(ROOT)
    os.environ["YULANG_CACHE"] = "off"
    current = sorted([
        *Path("examples").glob("[0-9][0-9]_*.yu"),
        *Path("examples/playground").glob("*.yu"),
        *Path("web/playground/examples").glob("*.yu"),
    ])
    with TemporaryDirectory() as tmp:
        archive = subprocess.check_output([
            "git", "archive", "301c0cfdf8", "spec", "web/playground/examples", "tests/yulang",
        ])
        subprocess.run(["tar", "-x", "-C", tmp], input=archive, check=True)
        frozen = extract(tmp, migrated=True, source_root=tmp)
        if len(frozen) != 610:
            raise ValueError(f"expected 610 fixed inputs, got {len(frozen)}")
        compare(old, new, frozen, ["check", "--types-full"])
    compare(old, new, current, ["check", "--types-full"])
    compare(old, new, current, ["run", "--depth", "131072"])


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
