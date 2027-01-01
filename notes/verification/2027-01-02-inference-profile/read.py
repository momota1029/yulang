"""Summarize CPU stack samples. Inclusive counters use membership, not occurrences."""
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
import sys

from mark import names
from stacks import records

p, out = map(Path, sys.argv[1:3])
out.mkdir()
paths = [Path(s).stem for s in sys.argv[3:]]
assert len(paths) == len(set(paths)) == 43
syntax = "crates/yu-core/src/effect/nominal/syntax/"
graph = syntax + "script/rows/graph/"
driver = "<yu_core::effect::nominal::syntax::script::Driver>::"
rows = "yu_core::effect::nominal::syntax::script::rows::"
symbols = {
    rows + "source::solve_component": "component",
    driver + "infer_linked_rows": "linked",
    driver + "expand_call": "expand",
    f"<{rows}source::Source>::expr": "expression",
    f"<{rows}source::Source>::local_functions": "local",
    f"<{rows}graph::Graph>::solve_from": "graph_solve",
    f"<{rows}graph::Graph>::generalize_slice": "generalize",
}
unknown = [("outside executable", "outside executable")]


def flags(frames):
    tags = set()
    for name, path in frames:
        if path.startswith("rowan-"):
            tags.add("rowan")
        if name in symbols:
            tags.add(symbols[name])
        if path.startswith(graph + "frontier.rs:"):
            tags.add("upper_stack")
        if path.startswith(graph + "upper.rs:"):
            line = path.split(":")[-1]
            if line.isdigit() and int(line) >= 30:
                tags.add("upper_stack")
        if path.startswith(graph + "upper_delta.rs:"):
            line = path.split(":")[-1]
            if line.isdigit() and (31 <= int(line) <= 40 or int(line) >= 52):
                tags.add("upper_stack")
    return tags


def short(path):
    return path.removeprefix(syntax).removeprefix("crates/")


def nearest(frames, include_rowan):
    for name, path in frames:
        if path.startswith(("crates/yu-", "crates/chasa")) or (include_rowan and path.startswith("rowan-")):
            return short(path)
    return "unattributed"


def write(file, header, rows):
    with (out / file).open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


subsets = ["warmup", "total", "large", "rest", "w1", "w2", "w3"]
metrics = ("rowan component linked expand upper_stack mi mi_rowan mi_component mi_expand "
           "expression local graph_solve generalize local_solver local_mi nested_component "
           "expand_component local_line_371 local_line_372 local_line_385").split()
quality = "samples complete capped invalid max_depth outside".split()
derived = ("inference upper upper_inference upper_matched mi_inference rowan_inference "
           "expand_inference local_inference local_inner local_apply graph_inference "
           "expr_inference component_inner").split()
summary, scope, cases, top = [], [], [], []
for run in ("plain", "stack", "marked"):
    if run != "plain":
        syms = {int(k): v for k, v in json.loads((p / f"{run}.json").read_text()).items()}
        tags = {pc: flags(frames) for pc, frames in syms.items()}
    stats = defaultdict(Counter)
    files = defaultdict(Counter)
    sites = defaultdict(Counter)
    for window, case, status, mask, pcs in records(p, run):
        hit = {"samples", ("complete", "capped", "invalid")[status]}
        if run != "plain":
            if pcs[0] not in syms:
                hit.add("outside")
            for pc in pcs:
                hit.update(tags.get(pc, ()))
            if "component" in hit and "expand" in hit:
                hit.add("expand_component")
            if "local" in hit:
                # The innermost local_functions frame attributes each sample
                # to one call site, even when a function contains another.
                frame = next(pc for pc in pcs if "local" in tags.get(pc, ()))
                positions = [loc for _, loc in syms[frame]
                             if loc.startswith(syntax + "script/rows/source/local.rs:")]
                if positions:
                    hit.add("local_line_" + positions[-1].rsplit(":", 1)[1])
            if "local" in hit and "graph_solve" in hit:
                hit.add("local_solver")
            if "component" in hit:
                depth = sum("component" in tags.get(pc, ()) for pc in pcs)
                if depth > 1:
                    hit.add("nested_component")
            leaf = syms.get(pcs[0], unknown)[0][0]
            if leaf.lstrip("_").startswith("mi_"):
                hit.add("mi")
                if "local" in hit:
                    hit.add("local_mi")
                for key in ("component", "rowan", "expand"):
                    if key in hit:
                        hit.add("mi_" + key)
            if window:
                frames = [frame for pc in pcs for frame in syms.get(pc, ())]
                head = nearest(frames, False)
                files["project"][head.split(":")[0]] += 1
                if "mi" in hit:
                    files["mi_origin"][nearest(frames, True).split(":")[0]] += 1
                    sites["mi_site"][head] += 1
                else:
                    sites["other_site"][head] += 1
        if run == "marked":
            hit.update(name for i, name in enumerate(names) if mask & (1 << i))
            if hit.intersection(("solve_with", "check_expression", "check_function_field",
                                 "solve_component", "solve")):
                hit.add("inference")
                for flag, column in [("mi", "mi"), ("rowan", "rowan"), ("expand", "expand"),
                                     ("local", "local"), ("graph_solve", "graph"),
                                     ("expression", "expr")]:
                    if flag in hit:
                        hit.add(column + "_inference")
            if "local" in hit and "apply" in hit:
                hit.add("local_apply")
            if "solve_inner" in hit:
                if "local" in hit:
                    hit.add("local_inner")
                if "solve_component" in hit:
                    hit.add("component_inner")
            if hit.intersection(("discharge", "resume", "start_upper")):
                hit.add("upper")
                if "inference" in hit:
                    hit.add("upper_inference")
                if "upper_stack" in hit:
                    hit.add("upper_matched")
        groups = (["total", "large" if case <= 3 else "rest", f"w{window}", case]
                  if window else ["warmup"])
        for group in groups:
            s = stats[group]
            s.update(hit)
            s["max_depth"] = max(s["max_depth"], len(pcs))
    for group in subsets:
        s = stats[group]
        summary.append([run, group, *(s[k] for k in quality[:-1]),
                        *([s[k] for k in ["outside", *metrics]] if run != "plain"
                          else [""] * (len(metrics)+1))])
        if run == "marked":
            scope.append([group, s["samples"], *(s[k] for k in derived + names)])
    if run == "marked":
        for i, name in enumerate(paths, 1):
            s = stats[i]
            cases.append([name, *(s[k] for k in ["samples", *derived, *metrics, *names])])
    for key, counts in [*files.items(), *sites.items()]:
        total = sum(counts.values())
        for label, n in counts.most_common(25):
            top.append([run, key, label, n, total])

write("summary.csv", ["run", "group", *quality, *metrics], summary)
write("scopes.csv", ["group", "samples", *derived, *names], scope)
write("cases.csv", ["case", "samples", *derived, *metrics, *names], cases)
write("origins.csv", ["run", "kind", "file_or_site", "samples", "denominator"], top)
