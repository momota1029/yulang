"""Use the existing inspect_at protocol. Run from the repository root."""
from pathlib import Path
import importlib.util
import sys
import tempfile

BASE = Path(__file__).resolve().parent.parent / "2026-12-30-layout-headers"


def program(depth, count):
    declarations = [
        f"struct box{i} {{part:box{i + 1}}}" for i in range(depth)
    ] + [f"struct box{depth} {{amount:int}}"]
    readers = [
        f"my read{i} (x:box0) = x" + ".part" * depth + ".amount"
        for i in range(count)
    ]
    # Assemble the value in steps to keep constructor nesting fixed.
    values = [f"my v{depth} = box{depth} {{amount:7}}"] + [
        f"my v{i} = box{i} {{part:v{i + 1}}}" for i in reversed(range(depth))
    ]
    return "\n".join(declarations + readers + values + ["say: read0 v0", ""])


def inputs(root):
    cases = {
        "short": program(3, 32),
        "medium": program(12, 32),
        "long": program(24, 32),
        "single": program(12, 1),
        "stats": "use std::stats::*\nsay: mean [1,2,3]\n",
        "missing": "use std::bioc::missing::*\nsay 1\n",
        "pcatools": Path("examples/bioc/pcatools.yu").read_text(),
    }
    for name, text in cases.items():
        (root / f"{name}.yu").write_text(text)
    return list(cases)


if __name__ == "__main__":
    spec = importlib.util.spec_from_file_location("layout_headers", BASE / "compare.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    driver.inputs = inputs
    if len(sys.argv) == 2:
        driver.summary(sys.argv[1])
    else:
        with tempfile.TemporaryDirectory() as directory:
            driver.compare(Path(directory))
