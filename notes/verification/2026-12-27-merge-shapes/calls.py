"""Count direct Callgrind edges in product merging and copy-on-write editing."""
from collections import Counter
import json
from pathlib import Path
import re
import sys


def collect(path):
    text = path.read_text()
    names = dict(re.findall(r"^c?fn=\((\d+)\) (.+)$", text, re.M))
    counts = Counter()
    for line in text.splitlines():
        if line.startswith("fn=("):
            caller = names[line[4:].split(")", 1)[0]]
        elif line.startswith("cfn=("):
            callee = names[line[5:].split(")", 1)[0]]
        elif line.startswith("calls="):
            n = int(line[6:].split()[0])
            if caller.endswith("product::ports::FieldPorts>::edit"):
                if callee.endswith("::clone_from_ref_in"):
                    counts["copies_all_edits"] += n
            if not caller.endswith(("shape::Classes>::merge", "ports::FieldPorts>::merge_shape")):
                continue
            if "rows::product::Field, usize" in callee:
                if ">::search_tree::<" in callee:
                    counts["search_tree"] += n
                elif ">::get_mut::<" in callee:
                    counts["get_mut"] += n
                elif callee.endswith(">::insert"):
                    counts["insert"] += n
            elif callee.endswith("VecDeque<(usize, usize)>>::grow"):
                counts["grow"] += n
    counts["lookups"] = counts["search_tree"] + counts["get_mut"]
    print(json.dumps(dict(profile=path.name, **counts)))


for arg in sys.argv[1:]:
    collect(Path(arg))
