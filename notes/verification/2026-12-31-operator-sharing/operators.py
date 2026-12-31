"""Compare public constraints, diagnostics and the two executions."""
from pathlib import Path
import sys


def programs():
    for levels in (1, 2, 3, 5, 8, 13, 21, 32):
        for tag, one, two, both in [
            ("div", "/2", "/3", "({x}, {y})"),
            ("output", "/2", "/3", "{x} + {y}"),
            ("roles", "/2", "/3", "({x} + {x}, {y} * {y}, {x} == {y})"),
            ("add", "+2", "+3", "({x}, {y}, {x} - {y})"),
            ("mixed", "+2", "*3", "({x}, {y}, {x} / {y})"),
        ]:
            x, y = "x" + one * levels, "x" + two * levels
            expr = both.format(x=f"({x})", y=f"({y})")
            for name, arg in [("int", "7"), ("float", "7.0"), ("bad", "false")]:
                yield f"{levels:02}_{tag}_{name}", f"pub f x = {expr}\nsay: f {arg}\n"


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    directory.mkdir()
    for name, source in programs():
        (directory / f"joint_{name}.yu").write_text(source)
