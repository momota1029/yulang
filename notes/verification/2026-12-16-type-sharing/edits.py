"""Count reusable ordered subtrees under fixed, balanced splitting.

Leaves have stable, distinct identities. Reuse requires equal arity, equal
ordered children, and unchanged inputs. No effects are run by this model.
"""
import csv
import sys


def branches(size, width, start=0):
    if size <= 1:
        return
    yield start, size
    count = min(width, size)
    small, extra = divmod(size, count)
    for index in range(count):
        length = small + (index >= count - extra)
        yield from branches(length, width, start)
        start += length


def edited(size, width, pos, insert):
    old = set(branches(size, width))
    new = reused = 0
    for start, length in branches(size + insert, width):
        new += 1
        if start <= pos < start + length:
            continue
        before = start - int(insert and start > pos)
        reused += (before, length) in old
    return new, new - reused


if __name__ == "__main__":
    assert list(branches(5, 2)) == [(0, 5), (0, 2), (2, 3), (3, 2)]
    assert edited(8, 2, 0, False) == (7, 3)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["leaves", "width", "edit", "branches", "changed"])
    for size in (1000, 10000, 100000):
        for width in (2, 4, 8, 16, 32):
            for name, pos, insert in [
                ("replace_mid", size // 2, False),
                ("insert_first", 0, True),
                ("insert_mid", size // 2, True),
                ("append", size, True),
            ]:
                writer.writerow([size, width, name, *edited(size, width, pos, insert)])
