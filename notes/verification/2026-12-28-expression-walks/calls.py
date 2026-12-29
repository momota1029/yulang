"""Count exact Callgrind call arcs for the annotation and source lookups."""
from collections import Counter
import json
from pathlib import Path
import re
import sys

SCRIPT = "yu_core::effect::nominal::syntax::script::"
WALK = "<bindings::dependencies::walk::Walk>::next"
TYPES = "<text::Modules>::types_at"
QUALIFIED = "<text::Modules>::qualified"
EDGES = {
    "next": (None, WALK),
    "scan_next": ("<bindings::dependencies::Reads>::scan", WALK),
    "next_annotated": (None, WALK + "_annotated"),
    "types_at": (None, TYPES),
    "expect_types": ("<Driver>::expect_in", TYPES),
    "annotate_types": ("rows::source::annotate_scoped", TYPES),
    "columns_types": ("lists::columns::annotation", TYPES),
    "qualified": (None, QUALIFIED),
    "local_qualified": ("<text::Modules>::local", QUALIFIED),
}


def count(path):
    text = path.read_text()
    names = {
        key: re.sub(r"'\d+$", "", name.replace(SCRIPT, ""))
        for key, name in re.findall(r"^c?fn=\((\d+)\) (.+)$", text, re.M)
    }
    counts = Counter()
    for line in text.splitlines():
        if line.startswith("fn=("):
            caller = names[line[4:].split(")", 1)[0]]
        elif line.startswith("cfn=("):
            callee = names[line[5:].split(")", 1)[0]]
        elif line.startswith("calls="):
            n = int(line.split()[0][6:])
            counts[caller, callee] += n
            counts[None, callee] += n
    task, version = path.stem.split("-")
    return dict(task=task, version=version, **{k: counts[v] for k, v in EDGES.items()})


if __name__ == "__main__":
    for file in sys.argv[1:]:
        print(json.dumps(count(Path(file))))
