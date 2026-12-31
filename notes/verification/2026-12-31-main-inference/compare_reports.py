"""Compare two probe.rs --report files and classify cross-backend observations."""

import argparse
import re
from collections import Counter
from itertools import zip_longest


def triples(path):
    with open(path, encoding="utf-8") as lines:
        for a, b, c in zip_longest(lines, lines, lines):
            if not c:
                raise ValueError(f"Incomplete record in {path}")
            name = a.split(" ", 1)[0]
            if not all(
                line.startswith(f"{name} {mode} ")
                for line, mode in zip((a, b, c), ("check", "script", "cps"))
            ):
                raise ValueError(f"Misaligned records for {name}")
            yield name, a, b, c


def classify(name, check, script, cps):
    public = check.startswith(f"{name} check Ok(")
    # Debug reports from this corpus end in a warning list or a Diagnostic.
    plain = re.findall(r"\) (Ok\(\[|Err\(Diagnostic \{)", check)
    if len(plain) != 1:
        raise ValueError(f"Unexpected plain check result for {name}")
    if public != plain[0].startswith("Ok("):
        return "different check modes"
    if not public:
        if (
            check.startswith(f"{name} check Err(")
            and " script Err " in script
            and " cps Err " in cps
        ):
            return "rejected"
        return "different acceptance"
    if " script Err " in script:
        return "inspect failed"
    if " cps Err " in cps:
        return (
            "outside CPS"
            if " cps Err OutsideSubset(" in cps
            else "CPS compilation failed"
        )
    # The final two fields contain the script bytes from compile_cps_at
    # and the CPS run result. Compare the independent inspect_at run too.
    match = re.search(r" (Ok\(.*\)) (\[[0-9, ]*\]) Ok\(\2\)$", cps)
    if match and script.rstrip().endswith(" " + match[1] + " " + match[2]):
        return "same output"
    match = re.search(r" (Err\(Abort\(.*?\)\)) (\[[0-9, ]*\]) \1$", cps)
    if match and script.rstrip().endswith(" " + match[1] + " " + match[2]):
        return "same abort"
    return "different execution"


def compare(before, after):
    counts = Counter()
    names = set()
    for old, new in zip_longest(triples(before), triples(after)):
        if old != new:
            raise ValueError(f"Different reports near {(old or new)[0]}")
        name = old[0]
        if name in names:
            raise ValueError(f"Duplicate input {name}")
        names.add(name)
        outcome = classify(*old)
        if outcome not in ("rejected", "same output", "same abort"):
            print(outcome, name)
        counts[outcome] += 1
    if not counts:
        raise ValueError("Empty comparison")
    print("identical reports", len(names))
    for outcome, number in sorted(counts.items()):
        print(outcome, number)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before")
    parser.add_argument("after")
    args = parser.parse_args()
    compare(args.before, args.after)
