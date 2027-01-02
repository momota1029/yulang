"""Measure the CLI print callback. The inner VM symbols differ after inlining."""
from pathlib import Path

prior = Path(__file__).resolve().parent.parent / "2027-01-02-print-blocks/intervals.py"
src = prior.read_text()
start = src.index('    vm, = [line.split')
end = src.index('    dest = root', start)
src = src[:start] + '''    vm = "yuami::invoke::{closure#16}"
    assert sum(line.endswith(" " + vm) for line in symbols.splitlines()) == 1
''' + src[end:]
exec(compile(src, str(prior), "exec"), {"__file__": str(prior)})
