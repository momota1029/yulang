"""Count non-inlined Slot::clone calls and inclusive Ir in math_pdf --flow."""
from collections import Counter
import json
from pathlib import Path
import re
import sys


def profile(dest):
    raw = dest.with_suffix(".cg").read_text()
    names = dict(re.findall(r"^c?fn=\((\d+)\) (.+)$", raw, re.M))
    calls = Counter()
    for line in raw.splitlines():
        if line.startswith("fn=("):
            caller = names[line[4:].split(")", 1)[0]]
        elif line.startswith("cfn=("):
            callee = names[line[5:].split(")", 1)[0]]
        elif line.startswith("calls=") and callee.endswith("vm::Slot as core::clone::Clone>::clone"):
            calls[caller] += int(line[6:].split()[0])

    def count(fragment):
        return sum(v for k, v in calls.items() if fragment in k)

    report = dest.with_suffix(".cg-text").read_text().splitlines()

    def inclusive(fragment):
        rows = [int(s.split()[0].replace(",", "")) for s in report
                if fragment in s and "math_pdf::layout" in s]
        if len(rows) != 1:
            raise ValueError((dest, fragment, rows))
        return rows[0]

    trace = (dest.parent / f"counter-{dest.name}.txt").read_text()
    windows = re.findall(r"^window (\d+) (\d+)$", trace, re.M)
    [total] = re.findall(r"^clones (\d+)$", trace, re.M)
    return dict(slot_clones=int(total), windows=len(windows),
                window_slots=sum(int(n) for n, _ in windows),
                callgrind_clones=sum(calls.values()),
                rc=count("Rc<[yu_core::recursive::branch::vm::Slot]>>::from_iter_exact"),
                restore=count("handlers::locals::Locals>::restore"),
                run_ir=inclusive("branch::Program>::run_session::<"),
                handler_ir=inclusive("handlers::Runtime>::execute::<"),
                total_ir=int(re.search(r"^totals: (\d+)", raw, re.M)[1]))


for task in ["paths", "graphics"]:
    for version in sys.argv[2:]:
        counts = profile(Path(sys.argv[1]) / f"{task}-{version}")
        print(json.dumps(dict(task=task, version=version, **counts)))
