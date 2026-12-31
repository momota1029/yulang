"""Generate map lookup workloads and one-line answers from Python dictionaries."""
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
PROBE = (HERE.parent / "2026-12-30-map-and-text/samples/probe.yu").read_text()


def feedback(table, count, modulus):
    hits = total = 0
    for i in range(count):
        key = (total + i) % modulus
        if key in table:
            hits += 1
            total += table[key]
    return hits, total


def prepare(folder, size, modulus, count):
    folder.mkdir(parents=True, exist_ok=True)

    def write(name, source, answer):
        (folder / f"{name}.yu").write_text(source)
        (folder / f"{name}.out").write_text(f"{answer}\n")

    table = {i * 233 % size: i + 1 for i in range(size)}
    keys = [i * 421 % modulus for i in range(count)]

    def summary(mapping, queries):
        values = [mapping[k] for k in queries if k in mapping]
        return len(values), sum(values)

    probe = (PROBE.replace("1021", str(size)).replace("1531", str(modulus))
             .replace("16384", str(count)))
    head, body = probe.split("my visit ", 1)
    key = f"(std::int::mod (i*421) {modulus})"
    indexes = f"(0..<{count})"
    answer = summary(table, keys)
    write("setup", head + "say: size original\n", len(table))
    write("probe", probe, answer)
    write("descending", probe.replace("a < b", "a > b"), answer)

    present = [i * 421 % size for i in range(count)]
    write("hits", probe.replace(key, f"(std::int::mod (i*421) {size})"),
          summary(table, present))
    write("misses", probe.replace(key, f"({key} + {size})"),
          summary(table, (k + size for k in keys)))

    write("bound", probe.replace(f"case get original {key}:",
                                 f"my k = {key}\n    case get original k:"), answer)
    write("captured", head + rf"""my query m factor =
    {indexes}.fold (0, 0): \(hits, total) i ->
        case get m (std::int::mod (i*factor) {modulus}):
            just v -> (hits + 1, total + v)
            nil -> (hits, total)
say: query original 421
""", answer)

    # Keep the number of queries fixed while changing reuse and key spacing.
    sparse = (probe.replace(f"std::int::mod (i*233) {size}",
                            f"((std::int::mod (i*233) {size})*65537-100000)")
              .replace(key, f"({key}*65537-100000)"))
    write("sparse", sparse, answer)
    write("distinct", probe.replace(key, "i"), summary(table, range(count)))
    write("repeat", probe.replace(key, "(std::int::mod i 7)"),
          summary(table, (i % 7 for i in range(count))))
    write("feedback", probe.replace(key, f"(std::int::mod (total+i) {modulus})"),
          feedback(table, count, modulus))

    # Materialize the keys only. Consume each lookup result inside the fold.
    visit = "my visit " + body.replace(key, "i").replace(indexes, "keys")
    key_list = rf"my keys = {indexes}.map: \i -> {key}"
    write("integers", head + key_list + "\n" + visit, answer)
    entry_key = f"std::int::mod (i*233) {size}"
    text_head = (head.replace("lt a b", "lt (a:str) (b:str)")
                 .replace(entry_key, f"({entry_key}).show"))
    write("strings", text_head + key_list + ".show\n" + visit,
          summary({str(k): v for k, v in table.items()}, map(str, keys)))

    scalar = head + f"""my visit total i =
    case get original {key}:
        just v -> total + v
        nil -> total
say:{indexes}.fold 0 visit
"""
    write("scalar", scalar, answer[1])
    write("default", scalar.replace("nil -> total", "nil -> total + 7"),
          sum(table.get(k, 7) for k in keys))
    write("weighted", scalar.replace("total + v", "total + v * i"),
          sum(i * table.get(k, 0) for i, k in enumerate(keys)))


if __name__ == "__main__":
    root = Path(sys.argv[1])
    prepare(root / "cases", 1021, 1531, 16384)
    prepare(root / "small", 17, 23, 73)
