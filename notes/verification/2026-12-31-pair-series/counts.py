"""Select the second BFS run and direct VM calls (both runs) from Callgrind."""
from pathlib import Path
import re
import sys

lines = Path(sys.argv[1]).read_text().splitlines()
def unique(label):
    [line] = (s for s in lines if " * " in s and label in s)
    return lines.index(line)

second = unique("count::measured::")
print("second_run_instructions", int(lines[second].split()[0].replace(",", "")))
start = unique("machine::Machine<false>>::run::")
print("two_runs_inclusive_instructions calls callee")
for line in lines[start+1:]:
    if " > " not in line:
        break
    if any(x in line for x in ("value::V>::index ", ">>::cell ", "V as core::clone::Clone",
                                "drop_glue::<yu_core::effect::nominal::syntax::script::cps::program::value::V> ")):
        m = re.search(r"^\s*([0-9,]+).*?>\s+\?\?\?:(.*?) \(([0-9,]+)x\)", line)
        assert m
        print(int(m[1].replace(",", "")), int(m[3].replace(",", "")),
              m[2].replace("yu_core::effect::nominal::syntax::script::cps::program::",""))
