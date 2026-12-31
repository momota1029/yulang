"""Sizes of the dispatch function and, if present, the split instruction handlers."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1])
methods = "publish recognize select_widths raise write_output format_value widen_value general_binary make_closure send_to".split()
print("build", "loop", "drop_sites", *methods, "sum", sep="\t")
for v in ("before", "latest", "after", "normal"):
    path = root / v
    if v in ("latest", "normal") and len(sys.argv) > 2:
        path /= sys.argv[2]
    symbols = subprocess.check_output(["nm", "-SC", path / "run-base"], text=True)
    sizes = {}
    for row in symbols.splitlines():
        m = re.search(r"::machine::Machine<false>>::(\w+)(?:::|$)", row)
        if m and m[1] in ["run", *methods]:
            assert m[1] not in sizes, row
            sizes[m[1]] = int(row.split()[1], 16)
            if m[1] == "run":
                start = int(row.split()[0], 16)
    body = subprocess.check_output(["objdump", "-dC", f"--start-address={start}",
                                    f"--stop-address={start + sizes['run']}", path / "run-base"], text=True)
    target = "<core::ptr::drop_glue::<yu_core::effect::nominal::syntax::script::cps::program::value::V>>"
    sites = sum("call" in line and line.endswith(target) for line in body.splitlines())
    print(v, sizes["run"], sites, *(sizes.get(k, 0) for k in methods), sum(sizes.values()), sep="\t")
