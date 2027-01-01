"""First use fresh threads only, then the 43 inputs and fresh threads in their usual order."""
from pathlib import Path
import sys

p = Path(sys.argv[1]) / "bench/probe.rs"
s = p.read_text()
loop = "    for sample in 0..6 {"
case = "            let (case, count) = (&input.name, input.batch);"
assert s.count(loop) == s.count(case) == 1
s = s.replace(loop, """    for round in 0..12 {
        let sample = round % 6;""")
s = s.replace(case, case + """
            if round < 6 && !case.starts_with("cold-") {
                continue;
            }""")
p.write_text(s)
