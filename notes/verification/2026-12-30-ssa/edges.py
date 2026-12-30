"""Combine caller and callee branches and probe the cutoff on both sides."""
from pathlib import Path
import sys


def cases(root):
    root.mkdir()
    for n in (63, 64, 129, 1024):
        for limit in (0, 17, n + 1):
            for split in (0, 7, n + 1):
                # The send may be skipped every time. The final send is
                # outside the loop so its result checks the live handler.
                a, s = 3, 5
                for i in range(n):
                    if i < limit:
                        if i < split:
                            a += s + i
                            s += 2 * i
                        else:
                            a += s - 1
                            s -= i
                    else:
                        a -= 1
                if 1 < split:
                    a += s + 1
                    s += 2
                else:
                    a += s - 1
                    s -= 1
                name = f"cut_{n}_{limit}_{split}"
                (root / (name + ".yu")).write_text(f"""act out:
    our give: int -> int
my numbers n =
    my $a = 3
    for i in 0..<n:
        if i < {limit}:
            my delta = out::give i
            &a += delta
        else: &a -= 1
    my last = out::give 1
    $a+last
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < {split}: total(k (s+v), s+2*v) else: total(k (s-1), s-v)
    ans -> ans+s
say: total(numbers {n}, 5)
""")
                (root / (name + ".out")).write_text(f"{a+s}\n")


if __name__ == "__main__":
    d = Path(sys.argv[1])
    if len(sys.argv) == 2:
        cases(d)
    else:
        results = Path(sys.argv[2]).read_text().splitlines()[1:]
        assert len(results) == len(list(d.glob("*.out")))
        for line in results:
            case, *_, value = line.split("\t")
            expected = (d / (case + ".out")).read_text().strip()
            assert value == f'"{expected}\\n"', (case, value, expected)
