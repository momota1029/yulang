"""Reference decisions for unsorted, duplicate, empty and unequal inputs."""
from itertools import product
from pathlib import Path
import runpy
import sys

loops = runpy.run_path(str(Path(__file__).with_name("cursors.py")))


def reference(a, b, mode):
    i = j = 0
    out = []
    while i < len(a) and j < len(b):
        x, y = a[i], b[j]
        if mode == "both" and x == y:
            out.append(x)
            i += 1
            j += 1
        elif (x > y if mode == "greater" else x <= y if mode == "left" else x < y):
            if mode != "both":
                out.append(x)
            i += 1
        else:
            if mode != "both":
                out.append(y)
            j += 1
    if mode != "both":
        out.extend(a[i:] + b[j:])
    return out


def generate(folder):
    folder.mkdir(exist_ok=True)
    values = [list(xs) for n in range(5) for xs in product((-1, 0, 1), repeat=n)]
    for label, code in [("less", loops["JOIN"]), ("greater", loops["JOIN"].replace("x < y", "x > y")),
                        ("left", loops["JOIN"].replace("x < y", "not (y < x)")), ("both", loops["COMMON"])]:
        src = folder / (label + ".yu")
        src.write_text(code + f"""my lists = {values}
for a in lists:
    for b in lists:
        say: combine([],a,b)
""")
        with src.with_suffix(".out").open("w") as f:
            for a, b in product(values, repeat=2):
                print(reference(a, b, label), file=f)


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
