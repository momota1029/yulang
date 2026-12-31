"""Check different progressions, plus the same fold with division of its state."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "2026-12-31-first-traversal"))
import cold

columns = [
    ("linear", "i", lambda i: i),
    ("negative", "std::int::mod (i*233-1000000) (-1021)",
     lambda i: -((1000000 - i*233) % 1021)),
    ("quotient", "std::int::div (i*233-1000000) (-1021)",
     lambda i: (1000000 - i*233) // 1021),
    ("cross", "std::int::mod (i*233-500000) 1021",
     lambda i: (i*233-500000) % (1021 if i*233 >= 500000 else -1021)),
]
cold.cases = [name for name, _, _ in columns] + ["divide", "plain_divide", "repeat"]


def prepare(root, work):
    folder = work / "cases"
    folder.mkdir()
    for k in cold.engines:
        (work / ("run-cold-" + k)).symlink_to(root / ("run-cold-" + k))

    def save(name, src, answer):
        (folder / (name + ".yu")).write_text(src)
        (folder / (name + ".out")).write_text(f"{answer}\n")

    for case in ("repeat", "divide"):
        for suffix in (".yu", ".out"):
            name = case + suffix
            (folder / name).symlink_to(root / "cases" / name)
    original = "std::int::mod (i*233) 1021"
    for name, field, value in columns:
        src = (folder / "repeat.yu").read_text().replace(original, field)
        total = sum(2*(value(i)+i+1) + value(i)*(i+1) for i in range(4096))
        save(name, src, total)
    s = 0
    for i in range(4096):
        s = (s + 7*i + i+1) // 3
    save("plain_divide", (folder / "divide.yu").read_text().replace(original, "i"), s)


if __name__ == "__main__":
    path = Path(sys.argv[1]).resolve()
    assert __debug__
    if path.is_dir():
        with TemporaryDirectory(dir=path) as tmp:
            prepare(path, Path(tmp))
            cold.measure(Path(tmp))
    else:
        cold.report(path)
