"""Extend the existing Cachegrind totals with data on the scalar path."""
from pathlib import Path

prior = Path("notes/verification/2027-01-02-print-dispatch/counts.py")
src = prior.read_text()
marker = '    if ">::run_session::<false,"'
assert src.count(marker) == 1
src = src.replace(marker, '''    if name.endswith("::vm::select::Binary>::evaluate"):
        return "evaluate"
    for group in ("borrowed", "compare_or_append"):
        if name.endswith("::branch::Op>::" + group):
            return group
    if ">::execute_with_roots::" in name and ">::run_with_print_inputs<" in name:
        return "execute_with_roots"
    if ">::prepare_block::" in name:
        return "prepare_block"
''' + marker)
exec(compile(src, str(prior), "exec"))
