"""Callgrind inclusive costs. Rows can contain other rows and must not be added."""
from collections import Counter
import csv
from pathlib import Path
import sys

d = Path(sys.argv[1])
rows = csv.writer(sys.stdout, lineterminator="\n")
rows.writerow("version case symbol calls inclusive_Ir".split())


def lookup(name):
    if name == "yuami::invoke::{closure#16}":
        return "callback"
    if name.endswith("::vm::select::Binary>::evaluate"):
        return "evaluate"
    if name.startswith("<yu_core::recursive::branch::Program>::run_session::<false,") and (
            ">::run_with_print_inputs<std::io::stdio::StdoutLock," in name):
        return "run_session"
    if name.startswith("<yu_core::recursive::branch::vm::tape::Tape>::prepare_block::"):
        return "prepare_block"
    if name.startswith("<yu_core::recursive::branch::Program>::group_selections::"):
        return "group_selections"
    for group in ("borrowed", "compare_or_append"):
        if name.endswith("::branch::Op>::" + group):
            return group
    if name.endswith("::vm::select::literal"):
        return "literal"
    if name.endswith("::vm::Slot>::copy_scalar"):
        return "copy_scalar"
    if name.endswith("::script::Script>::new"):
        return "new"


for version in sys.argv[2:]:
    for case in ("paper", "math"):
        calls = Counter()
        work = Counter()
        lines = (d / f"calls-{version}-{case}/out.cg").read_text().splitlines()
        assert "events: Ir" in lines
        caller = ""
        for i, line in enumerate(lines):
            if line.startswith("fn="):
                caller = line[3:]
            if line.startswith("cfn=") and (group := lookup(line[4:])):
                assert lines[i + 1].startswith("calls=")
                calls[group] += int(lines[i + 1].split()[0][6:])
                work[group] += int(lines[i + 2].split()[1])
                if group == "copy_scalar" and caller.endswith("::select::Selection>::execute"):
                    calls["selection_copy"] += int(lines[i + 1].split()[0][6:])
                    work["selection_copy"] += int(lines[i + 2].split()[1])
        assert calls["new"] == 1 and calls["prepare_block"] > 0
        for group in sorted(calls):
            rows.writerow([version, case, group, calls[group], work[group]])
