"""Collect specific call edges and inclusive costs. Never add them to totals."""
import re
import sys
from pathlib import Path

d = Path(sys.argv[1])
print("document\ttotal\tcompile_body\tsolve_with\theader\tinitializers\temit_single")
for name in ("en", "en-full", "ja", "ja-full"):
    lines = (d / (name + ".txt")).read_text().splitlines()

    def count(pattern):
        found = [int(line.split()[0].replace(",", "")) for line in lines if re.search(pattern, line)]
        assert len(found) == 1, (name, pattern, found)
        return found[0]

    print(name, count("PROGRAM TOTALS"), count(r"\* +.*::compile_body "),
          count(r"\* +.*::solve_with "), count(r"> +.*::solve_with \(1x\)"),
          count(r"> +.*::solve_with \(17x\)"), count(r"> +.*::emit_expression \(1x\)"),
          sep="\t")
