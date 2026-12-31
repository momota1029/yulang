"""Caller of the destructor registration in each collected VM interval."""
from pathlib import Path
import sys

print("case", "calls", "caller", sep="\t")
for path in sorted(Path(sys.argv[1]).glob("*.ir")):
    fn = ""
    calls = 0
    callers = []
    for row in path.read_text().splitlines():
        if row.startswith("fn="):
            fn = row[3:]
        if row.startswith("cfn=std::sys::thread_local::destructors::"):
            callers.append(fn.split("::machine::")[-1])
        if row.startswith("calls=") and callers and calls < len(callers):
            assert row.split()[0] == "calls=1"
            calls += 1
    assert calls == len(callers)
    print(path.stem, calls, " | ".join(callers) or "-", sep="\t")
