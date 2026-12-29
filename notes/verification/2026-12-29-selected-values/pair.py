"""Keep the column and predicate fixed. Change only the appended expression."""
from pathlib import Path

DATA = r"my xs = (0..<200000).map: \i -> 0.25*std::int::mod(7919*i,16381)-1024.0"
FORMS = {
    "index": "if xs[i] > 750.0: a+[i] else: a",
    "value": "if xs[i] > 750.0: a+[xs[i]] else: a",
    "reverse": "if not (xs[i] > 750.0): a else: a+[xs[i]]",
    "prefix": "if xs[i] > 750.0: a+[xs[i]] else: a",
    "scaled": "if xs[i] > 750.0: a+[xs[i]*0.25] else: a",
    "nested": "if xs[i] > 750.0: (if xs[i] < 2100.0: a+[xs[i]] else: a) else: a",
    "bool": "if xs[i] > 750.0: a+[xs[i] < 2000.0] else: a",
}


def prepare(folder, case, mode="prepared", complete=False):
    assert mode == "prepared"
    src = folder / (case + ".yu")
    out = src.with_suffix(".out")
    start = [-10.0, 1083.25] if case == "prefix" else []
    values = start.copy()
    for i in range(200_000):
        x = 0.25*((7919*i) % 16381)-1024.0
        if x > 750.0 and (case != "nested" or x < 2100.0):
            y = {"index": i, "scaled": x * 0.25, "bool": x < 2000.0}.get(case, x)
            values.append(y)
    indices = [0, 1, 2, len(values)//2, len(values)-1]
    program = DATA + "\nsay 0\nmy take a i = " + FORMS[case]
    program += f"\nmy p = (0..<200000).fold {start} take\nsay 1\n"
    program += "say (builtin::length p, " + ", ".join(f"p[{i}]" for i in indices) + ")\n"
    if complete:
        program += "say p\n"
    src.write_text(program)
    result = str((len(values), *(values[i] for i in indices))).lower()
    if complete:
        result += "\n" + str(values).lower()
    out.write_text("0\n1\n" + result + "\n")
    return src, out


if __name__ == "__main__":
    import sys
    for case in FORMS:
        prepare(Path(sys.argv[1]), case, complete="--full" in sys.argv[2:])
