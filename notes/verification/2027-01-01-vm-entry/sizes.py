"""The same fold on both sides of the stack and block size boundaries."""
from decimal import Decimal
from pathlib import Path
import sys

import repeated

sizes = [1, 3, 8, 15, 16, 17, 32, 128, 255, 256, 257]


def cases():
    for n in sizes:
        # Change the lower bound on every call. Keep the number of calls fixed.
        yield f"n{n:03}", f"""my $s = 0
for j in 1..512:
    &s += (j..<(j+{n})).fold 7: \\t i -> t+(i*2+1)
say $s
""", sum(7 + n*(2*j + n) for j in range(1, 513))


def inputs(root, _):
    return root / "sizes", [(name, Decimal(answer)) for name, _, answer in cases()]


mode, root = sys.argv[1], Path(sys.argv[2]).resolve()
if mode == "prepare":
    folder = root / "sizes"
    folder.mkdir()
    for name, source, answer in cases():
        (folder / (name + ".yu")).write_text(source)
        (folder / (name + ".out")).write_text(f"{answer}\n")
elif mode == "measure":
    repeated.measure.cases = inputs
    repeated.measure.measure(root, mode)
elif mode == "report":
    repeated.measure.report(root)
else:
    sys.exit(2)
