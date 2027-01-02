"""All six orders equally often. Keep the run in each process unmodified."""
from pathlib import Path
from itertools import permutations
import sys

d = Path(sys.argv[1])
here = Path(__file__).resolve().parent
orders = list(permutations(["before", "first", "after"]))
path = (here / "twice.py" if sys.argv.pop(2) == "twice"
        else d / "old/notes/verification/2027-01-01-vm-literals/bench.py")
src = path.read_text()
if path.name == "twice.py":
    src = src.replace('list(procs)[::1 if trial % 2 == 0 else -1]', 'orders[(trial - 1) % 6]')
else:
    start = src.index("            order = list(workers)")
    end = src.index("            for version in order", start)
    src = src[:start] + "            order = orders[(trial - 1) % 6]\n" + src[end:]
assert sys.argv[3:] == list(orders[0]) and int(sys.argv[2]) % 6 == 0
assert "orders[(trial - 1) % 6]" in src
exec(compile(src, str(path), "exec"), {"__file__": str(path), "orders": orders})
