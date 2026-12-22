"""Materialize the on-disk use mod controls, from the repository root."""
import sys
from pathlib import Path


def generate(folder):
    def write(name, text):
        (folder / (name + ".yu")).write_text(text, encoding="utf-8")

    def stats(name):
        return Path("lib/std/stats" + name + ".yu").read_text(encoding="utf-8")

    folder.mkdir()
    write("fit_stats", Path("examples/fit_stats.yu").read_text(encoding="utf-8"))
    write("disk_fit", "use mod fit_stats::*\nsay: (probability 0.0, root 9.0, area 5 1.0)\n")
    # Remove the import in order.yu when joining the three source fragments.
    series = stats("/numeric") + "\n" + stats("/order").split("\n", 1)[1]
    main = stats("")
    write("series", series + "\n" + main[main.index("pub describe"):])
    write("disk_mean", "use mod series::*\nsay: mean [2,3,4]\n")
    write("disk_desc", "use mod series::*\nsay: [2,3,4] | describe\n")
    for n in (32, 160):
        chunks = [
            f"""my scale{i}(x: float) = x*{i+1}.0+1.0
pub shift{i}(xs: list float) =
    my f a x = a+scale{i} x
    xs.fold 0.0 f
pub apply{i} f xs = f (shift{i} xs)
pub metric{i} xs =
    my y = apply{i} scale{i} xs
    {{score:y, ok:y>0}}
pub result{i} xs = (metric{i} xs).score
"""
            for i in range(n)
        ]
        write(f"score{n}", "\n".join(chunks))
        write(f"disk_{n}", f"use mod score{n}::*\nsay: result{n-1} [1,2,3]\n")

    write("wrapper", "use mod score160::*\nmy score xs = result159 xs + base\n"
                     "my base = 1\nsay: score [1,2,3]\n")
    write("bad", 'pub answer x = x+1\nmy broken(x: int): int = "not a number"\n')
    write("disk_bad", "use mod bad::*\nsay: answer 12\n")
    write("late", r'''pub least(xs: list float) = xs.fold xs[0] (\a x -> if x < a: x else: a)
pub bump x = x+seed
my seed = {say "seed"; 1+2}
my pair = {say "pair"; (1,2)}
''')
    write("disk_late", "use mod late::*\nsay (least [4.0,3.0,7.0],bump 39)\n")


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
