"""Materialize map construction workloads and independent one-line answers."""
from pathlib import Path
import sys


SAMPLES = Path(__file__).resolve().parent.parent / "2026-12-30-map-and-text/samples"
PROBE = (SAMPLES / "probe.yu").read_text()
CREATE = (SAMPLES / "create.yu").read_text()


def digest(table, descending=False):
    total = 0
    for key in sorted(table, reverse=descending):
        number = len(key) if isinstance(key, str) else key
        total = (total * 31 + number * 3 + table[key]) % 1000003
    return total


def prepare(folder, size, modulus, count, distinct):
    folder.mkdir(parents=True, exist_ok=True)

    def write(name, program, answer):
        (folder / f"{name}.yu").write_text(program)
        (folder / f"{name}.out").write_text(f"{answer}\n")

    pairs = [(i * 233 % size, i + 1) for i in range(size)]
    table = dict(pairs)
    probe = (PROBE.replace("1021", str(size)).replace("1531", str(modulus))
             .replace("16384", str(count)))
    setup = probe.split("my visit ", 1)[0] + "say: size original\n"
    producer, _ = setup.split("my entries = ", 1)[1].split("\n", 1)
    queries = (i * 421 % modulus for i in range(count))
    hits = [table[k] for k in queries if k in table]
    write("probe", probe, (len(hits), sum(hits)))
    write("setup", setup, len(table))
    write("entries", f"my entries = {producer}\nsay: builtin::length entries\n", len(pairs))
    # Construct the same pair values at runtime without a mapping callback.
    literal = "[" + ",".join(f"({k},{v})" for k, v in pairs) + "]"
    write("literal", setup.replace(producer, literal), len(table))

    create = CREATE.replace("1021", str(size))
    key = f"std::int::mod (i*233) {size}"
    assert producer in create and key in producer
    write("digest", create, (len(table), digest(table)))
    for name, expression, keys in [
        ("sorted", "i", range(size)),
        ("reverse", f"{size - 1}-i", reversed(range(size))),
        ("duplicate", f"std::int::mod (i*233) {distinct}",
         (i * 233 % distinct for i in range(size))),
    ]:
        mapping = {k: i + 1 for i, k in enumerate(keys)}
        write(name, create.replace(key, expression), (len(mapping), digest(mapping)))
    write("descending", create.replace("a < b", "a > b"),
          (len(table), digest(table, descending=True)))
    text = {str(k): v for k, v in pairs}
    strings = (create.replace("lt a b", "lt (a:str) (b:str)")
               .replace(key, f"({key}).show").replace("k*3", "k.len*3"))
    write("strings", strings, (len(text), digest(text)))

    # Keep the pair list observable after from_list, and an older map after edits.
    middle = size // 2
    reuse = setup.removesuffix("say: size original\n") + f"""my (k, v) = entries[{middle}]
say: (size original, k, v, builtin::length entries)
"""
    write("reuse", reuse, (len(table), *pairs[middle], len(pairs)))
    before, _ = create.split("say ", 1)
    edits = before + f"""my changed = insert (remove original {middle}) 0 12345
say: (digest original, size changed, digest changed)
"""
    changed = table.copy()
    del changed[middle]
    changed[0] = 12345
    write("snapshot", edits, (digest(table), len(changed), digest(changed)))


if __name__ == "__main__":
    root = Path(sys.argv[1])
    prepare(root / "cases", 1021, 1531, 16384, 97)
    prepare(root / "small", 17, 23, 73, 5)
