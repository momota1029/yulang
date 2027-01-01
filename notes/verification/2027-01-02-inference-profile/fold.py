"""Export selected call paths of the unmarked binary in folded-stack format."""
from collections import Counter
import json
from pathlib import Path
import sys
from stacks import records

syntax = "yu_core::effect::nominal::syntax::"
rows = syntax + "script::rows::"
keep = {
    rows + "source::solve_component": "solve_component",
    rows + "source::handler::solve_in": "handler.solve_in",
}
for ty, methods in [
    (syntax + "prelude::Prelude", "compile_body link_with_lock"),
    (syntax + "script::Driver", "infer_linked_rows expand_call check_expression"),
    (rows + "source::Source", "expr local_functions apply capture_shapes"),
    (rows + "graph::Graph", "solve_from solve_inner prepare_shapes expand_shapes "
     "finish_values_from resolve_operators take_plans generalize_slice"),
]:
    for method in methods.split():
        keep[f"<{ty}>::{method}"] = f"{ty.split('::')[-1]}.{method}"


def select(frames):
    for name, path in frames:
        if name in keep:
            return keep[name]
        if path.startswith("rowan-"):
            return "rowan"
        if path.startswith("crates/yu-core/src/effect/nominal/syntax/script/rows/graph/frontier.rs:"):
            return "Graph.path_bounds"


def fold(p):
    syms = {int(k): v for k, v in json.loads((p / "stack.json").read_text()).items()}
    labels = {pc: select(frames) for pc, frames in syms.items()}
    counter = Counter()
    for window, _, _, _, pcs in records(p, "stack"):
        if not window:
            continue
        route = ["check_at"]
        for pc in reversed(pcs):
            label = labels.get(pc)
            if label and label != route[-1]:
                route.append(label)
        if pcs[0] not in syms:
            route.append("outside")
        elif syms[pcs[0]][0][0].lstrip("_").startswith("mi_"):
            route.append("mimalloc")
        counter[";".join(route)] += 1
    for key, n in sorted(counter.items()):
        print(key, n)


if __name__ == "__main__":
    fold(Path(sys.argv[1]))
