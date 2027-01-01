"""Disjoint counts by innermost component. All identities reset at each CASE."""
from collections import Counter, defaultdict
import csv
from pathlib import Path
import sys

out = Path(sys.argv[2])
out.mkdir(exist_ok=True)
totals = defaultdict(Counter)
inputs = defaultdict(Counter)
stacks = defaultdict(Counter)
modes = Counter()
transitions = Counter()
visits = Counter()
steps = ["solve_in", "snapshot", "solve_from", "solve_inner", "prepare_shapes",
         "resolve_operators", "finish_values_from", "check_bounds"]


def frame(parent=None, body=None, key=None, mode=None, trial=None):
    return dict(parent=parent, body=body, capture=key, mode=mode, trial=trial,
                work=Counter(), nodes=set(), end=None)


def finish(frames):
    exported, details = set(), set()
    for f in frames:
        w = f["work"]
        if not f["body"]:
            group = "outside"
        elif f["capture"] is None:
            group = "outer_" + f["end"]
        else:
            group = "local_" + f["end"]
            owner, params, enclosing, args, templates, members = f["capture"]
            assert members == len(f["body"].split(","))
            closed = not (params or enclosing or args or templates)
            w["single_member"] += members == 1
            w["no_capture"] += closed
            w["lifted"] += args
            w["one_to_four"] += 1 <= args <= 4
            w["wide"] += args > 4
            parent = f["parent"]
            stopped = False
            while parent is not None:
                stopped |= parent["end"] in ("stop", "error")
                parent = parent["parent"]
            w["outer_stop"] += stopped
            modes[f["mode"], f["end"], int(stopped)] += 1
            if f["end"] == "export":
                # A matching key is a filter only. Captured types and evidence
                # are not compared and a previous trial may have been discarded.
                key = f["body"], f["mode"], f["trial"], f["capture"]
                if f["body"] in exported:
                    group = "local_repeat"
                    w["matching_counts"] += key in details
                    w["matching_closed"] += closed and key in details
                exported.add(f["body"])
                details.add(key)
        totals[group].update(w)
        inputs[case].update(w)
        if group.startswith("local"):
            inputs[case].update({"local_"+k: w[k] for k in ("expr", "solve_from", "components")})
            if f["end"] == "export":
                inputs[case]["local_ok"] += 1
                inputs[case]["local_repeat"] += group == "local_repeat"


case = None
for line in open(sys.argv[1]):
    op, *data = line.split()
    if op == "CASE":
        assert not case
        case, = data
        assert case not in inputs
        frames = [frame()]
        f = frames[0]
        nodes, graphs = {}, {}
        capture = None
        continue
    if not case:
        continue
    w = f["work"]
    if op == "DONE":
        assert f is frames[0] and capture is None
        finish(frames)
        case = None
    elif op == "L":
        assert capture is None
        capture = tuple(map(int, data))
    elif op == "C":
        body, local, mode, trial = data
        assert int(local) == int(capture is not None)
        f = frame(f, body, capture, int(mode), trial)
        frames.append(f)
        f["work"]["components"] = 1
        capture = None
    elif op == "END":
        f["end"], = data
        f = f["parent"]
    elif op == "E":
        node, kind = data
        w["expr"] += 1
        w["expr_repeat"] += node in nodes
        w["expr_same_frame"] += node in f["nodes"]
        context = ("outside" if not f["body"] else "local" if f["capture"] else "outer",
                   f["mode"], f["trial"])
        if node in nodes:
            old, body = nodes[node]
            visits[(*old, *context, int(body == f["body"]))] += 1
        nodes[node] = context, f["body"]
        f["nodes"].add(node)
    elif op == "G":
        step, family, ports, pending, probe, decision, operators = data
        assert step in steps
        w[step] += 1
        if step == "solve_from":
            w["same_family"] += family in graphs
            w["probe"] += int(probe)
            w["decision"] += int(decision)
            w["solve_ports"] += int(ports)
            role = "decision" if int(decision) else "probe" if int(probe) else "normal"
            if family in graphs:
                previous, size = graphs[family]
                transitions[previous, role, int(size == (ports, pending))] += 1
            graphs[family] = role, (ports, pending)
    elif op == "DFS":
        roots, peak, grew, popped, sparse, cutoff = map(int, data)
        assert roots <= peak and peak <= popped
        a = stacks[case]
        a["walks"] += 1
        a["empty"] += not peak
        a["inline"] += 0 < peak <= 8
        a["spill"] += peak > 8
        a["grew"] += bool(grew)
        a["grew_inline"] += bool(grew) and peak <= 8
        a["pops"] += popped
        a["sparse"] += sparse
    elif op == "NAME":
        w["names"] += 1
        w["seen_names"] += int(data[0])
    else:
        assert op in ("ROW", "PORT", "GROUP", "OWNER", "TRY", "SINGLE", "PLAIN"), line
        w[op.lower()] += 1

assert case is None and len(inputs) == 43


def save(name, heading, items, columns):
    with (out / name).open("w") as file:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow([heading, *columns])
        for label, row in items:
            writer.writerow([label, *(row[c] for c in columns)])


def groups(rows):
    first = list(rows)[:3]
    assert first == ["stationarity", "regression", "pcatools"]
    large = sum((rows[k] for k in first), Counter())
    total = sum(rows.values(), Counter())
    return [("total", total), ("large", large), ("rest", total-large), *rows.items()]


columns = ("components expr expr_repeat expr_same_frame port row solve_from same_family "
           "probe decision solve_ports solve_in snapshot solve_inner prepare_shapes "
           "resolve_operators finish_values_from check_bounds single plain names seen_names "
           "group try owner matching_counts matching_closed single_member no_capture "
           "lifted one_to_four wide outer_stop").split()
save("activity.csv", "scope", [("total", sum(totals.values(), Counter())), *sorted(totals.items())], columns)
save("inputs.csv", "case", groups(inputs), columns + ["local_components", "local_ok", "local_repeat",
                                                     "local_expr", "local_solve_from"])
if stacks:
    save("walks.csv", "case", groups({key: stacks[key] for key in inputs}),
         "walks empty inline spill grew grew_inline pops sparse".split())


def distribution(name, columns, rows):
    with (out / name).open("w") as file:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow([*columns.split(), "count"])
        for key, n in rows.most_common():
            writer.writerow([*key, n])


distribution("modes.csv", "flags end outer_stop", modes)
distribution("solves.csv", "previous current same_size", transitions)
distribution("expressions.csv", "from flags trial to next_flags next_trial same_bodies", visits)
assert sum(transitions.values()) == sum(r["same_family"] for r in inputs.values())
assert sum(visits.values()) == sum(r["expr_repeat"] for r in inputs.values())
