"""Count direct calls to pair insertion and field lookup in Callgrind data."""

from collections import Counter
import json
from pathlib import Path
import re
import sys


def collect(path):
    lines = path.read_text().splitlines()
    names = dict(re.findall(r"^c?fn=\((\d+)\) (.+)$", "\n".join(lines), re.M))
    incoming = "hashbrown::map::HashMap<(usize, usize), (), rustc_hash::FxBuildHasher>>::insert"
    search = "::search_tree::<yu_core::effect::nominal::syntax::script::rows::product::Field>"
    calls = Counter()
    for line in lines:
        if line.startswith("fn=("):
            caller = names[line[4:].split(")", 1)[0]]
        elif line.startswith("cfn=("):
            callee = names[line[5:].split(")", 1)[0]]
        elif line.startswith("calls="):
            count = int(line[6:].split()[0])
            lookup = callee.endswith(search) and "rows::product::Field, usize," in callee
            if lookup and "::script::rows::shape::Classes>::merge" in caller:
                calls[(caller, "merge_search_tree")] += count
            if "::script::rows::graph::" not in caller:
                continue
            if not any(token in caller for token in ("::align_products", "Incoming>::", "Width>::align")):
                continue
            if callee.endswith(incoming):
                calls[(caller, "insert")] += count
            elif lookup:
                calls[(caller, "search_tree")] += count
            elif callee.endswith(("Incoming>::insert", "Incoming>::join", "Incoming>::replay")):
                calls[(caller, callee.rsplit("::", 1)[1] + "_incoming")] += count
    for (caller, name), count in calls.items():
        print(json.dumps(dict(profile=path.name, caller=caller, operation=name, count=count)))


if __name__ == "__main__":
    for argument in sys.argv[1:]:
        collect(Path(argument))
