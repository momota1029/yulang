"""Compare 32-bit Wasm and native ranges with exact Python integers."""
from pathlib import Path
import sys

folder = Path(sys.argv[1])
folder.mkdir()
for j, start in enumerate([-(2**80), -(2**63)-1, -(2**63), -1, 0, 2**63-2, 2**63-1, 2**80]):
    for k, (op, length) in enumerate([("..", -1), ("..", 0), ("..<", 0),
                                      ("..", 3), ("..<", 3), ("..", 15), ("..<", 17)]):
        stop = start + length
        case = folder / f"r{j}{k}"
        case.with_suffix(".yu").write_text(f"""my lo = {start}
my hi = {stop}
my r = lo{op}hi
say: r.map: \\x -> x
say: r.fold 7: \\s x -> s+x
say: [..r]
""")
        items = list(range(start, stop + int(op == "..")))
        case.with_suffix(".out").write_text(f"{items}\n{sum(items, 7)}\n{items}\n")
    for k, op in enumerate(["..", "<.."]):
        case = folder / f"o{j}{k}"
        case.with_suffix(".yu").write_text(f"""my lo = {start}
my r = (lo{op})
say r
for i in r:
    say i
    if i == lo+3: last
""")
        bound = "included" if k == 0 else "excluded"
        items = "".join(f"{i}\n" for i in range(start+k, start+4))
        case.with_suffix(".out").write_text(f"within ({bound} {start}, unbounded)\n{items}")
