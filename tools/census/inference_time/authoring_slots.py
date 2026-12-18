"""Compare runs at the same position using a saved authoring.py transcript."""
from pathlib import Path
from statistics import median

from authoring import pair_order, stages


def matches(lines):
    # Keep the actual process order. Never infer a side from its timing.
    rows = []
    for line in lines:
        if line.startswith("40-scripts "):
            break
        trial, side, *values = map(int, line.split())
        if trial != 1 + len(rows) // 2 or side not in (0, 1) or len(values) != 13:
            raise ValueError("invalid authoring row")
        rows.append((side, values))
    count, extra = divmod(len(rows), 2)
    if extra or not count or count % 2:
        raise ValueError("need an even number of complete pairs")
    order = [0] + [side for side, _ in rows[::2]]
    balanced = order != pair_order(count)
    if balanced and order != pair_order(count, balanced=True):
        raise ValueError("unexpected pair order")
    if any(side == order[i] for i, (side, _) in enumerate(rows[1::2], 1)):
        raise ValueError("duplicate version in a pair")

    # For 1,1,0,0 match trial 1 with 3 and 2 with 4. Both leaders then
    # follow the same kind of predecessor, including the warm-up.
    step = 2 if balanced else 1
    result = {}
    for i in range(count):
        if i // step % 2:
            continue
        first = "first after self" if order[i + 1] != order[i] else "first after other"
        for pos, label in enumerate([first, "second"]):
            a, b = sorted((rows[2 * i + pos], rows[2 * (i + step) + pos]))
            result.setdefault(label, []).append((a[1], b[1]))
    return result


def report(lines):
    slots = matches(lines)
    for name, indices in stages():
        print(name)
        for slot, pairs in slots.items():
            diff = [(b[k] - a[k]) / 1e6 for a, b in pairs for k in indices]
            print(f"  {slot}: {median(diff):+.3f} ms ({min(diff):+.3f} to {max(diff):+.3f}),"
                  f" version 1 faster {sum(d < 0 for d in diff)}/{len(diff)}")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path)
    report(parser.parse_args().record.read_text().splitlines())
