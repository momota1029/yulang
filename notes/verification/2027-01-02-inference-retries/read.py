"""Read events for one or more variants. Identities are local to one check."""
import csv
from collections import Counter, defaultdict
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
stats = defaultdict(Counter)
visits = Counter()
graphs = Counter()
totals = defaultdict(Counter)
waits = None


def scope():
    if "preview_uses" in stack:
        return "construction"
    if "probe_owners" in stack:
        return "owners"
    if "check_root" in stack:
        return "root"
    if "solve_with" in stack:
        return "group"
    return "other"


def record(old, new):
    where, frame, previous_root, preview = old
    end = "outside"
    if frame:
        end = frame["end"]
        if end == "stop":
            blocker, slot = frame["status"][:2]
            if frame.get("wait"):
                end = "wait_" + blocker
            elif slot == "1":
                end = "slot"
            else:
                end = "stop_" + blocker
    dest, nxt, next_root, later = new
    if where == dest == "construction":
        if preview == later:
            a["within_preview"] += 1
        elif previous_root == next_root:
            a["retry_preview"] += 1
        else:
            a["cross_root"] += 1
    visits[side, where, end, dest, bool(nxt)] += 1
    a["repeated"] += 1
    a["after_wait"] += end.startswith("wait_")
    a["after_slot"] += end == "slot"
    a["after_preview"] += where == "construction"


for file in sys.argv[2:]:
    side = Path(file).stem
    case = None
    sequence = []
    for line in open(file):
        op, *d = line.split()
        if op == "CASE":
            assert case is None
            case, = d
            assert (side, case) not in stats
            a = stats[side, case]
            sequence.append(case)
            stack, frames, repeated = [], [], []
            nodes, families = {}, {}
            checks, previews = [], []
            serial = 0
            wave = edges = None
        elif case is None:
            continue
        elif op == "DONE":
            assert not stack and not frames and wave is None and edges is None
            for old, new in repeated:
                record(old, new)
            totals[side].update(a)
            case = None
        elif op == "PUSH":
            stack.append(d[0])
            serial += 1
            if d[0] == "check_expression_once":
                checks.append(serial)
            if d[0] == "preview_uses":
                previews.append(serial)
                a["previews"] += 1
        elif op == "POP":
            name = stack.pop()
            if name == "check_expression_once":
                checks.pop()
            if name == "preview_uses":
                previews.pop()
        elif op == "C":
            a["attempts"] += 1
            frames.append({})
        elif op == "WAIT":
            sequence.append(tuple(d))
            a["waits"] += 1
            if frames:
                frames[-1]["wait"] = True
            else:
                a["outside_waits"] += 1
        elif op == "STATUS":
            frames[-1]["status"] = d
        elif op == "END":
            f = frames.pop()
            f["end"], = d
            a["blocked_stops"] += d[0] == "stop" and f["status"][0] == "blocked"
        elif op == "E":
            a["expressions"] += 1
            node, _ = d
            now = (scope(), frames[-1] if frames else None,
                   checks[-1] if checks else None, previews[-1] if previews else None)
            if node in nodes:
                repeated.append((nodes[node], now))
            nodes[node] = now
        elif op in ("PORT", "ROW", "RETAIN", "EXTEND", "REUSE"):
            a[op.lower()] += 1
        elif op == "WAVE":
            assert wave is None
            wave = "+".join(k for k, n in zip(("dot", "position", "read", "infix"), d) if int(n))
            a["waves"] += 1
        elif op == "ANSWER":
            assert wave is not None
            wave = None
        elif op == "EDGES":
            assert edges is None
            edges = d[-1][1:].split(",") if d[-1] != "/" else []
        elif op == "G":
            step, family, n, m, probe, decision, operators = d
            a[step] += 1
            if step == "envelope":
                a["model_ports"] += int(n)
                a["model_pending"] += int(m)
            if step != "solve_from":
                continue
            assert len(edges) == int(m)
            if side == "before" and family in families and probe == decision == "0":
                decision0, kind, ports, pending = families[family]
                if decision0 == "1":
                    if edges == pending:
                        transition = "same"
                    elif edges[:len(pending)] == pending:
                        transition = "append"
                    else:
                        transition = "other"
                    graphs[kind or "outside", transition, n == ports] += 1
            families[family] = (decision, wave, n, edges)
            edges = None
    assert case is None
    if waits is None:
        waits = sequence
    assert waits == sequence


def write(name, header, rows):
    with (out / (name + ".csv")).open("w") as f:
        table = csv.writer(f, lineterminator="\n")
        table.writerow(header)
        table.writerows(rows)


columns = ("attempts", "blocked_stops", "waits", "outside_waits", "expressions",
           "repeated", "after_wait", "after_slot", "after_preview", "port", "row",
           "waves", "solve_from", "solve_inner", "align", "envelope", "model_ports",
           "model_pending", "retain", "extend", "reuse",
           "previews", "within_preview", "retry_preview", "cross_root")
write("counts", ["variant", "case", *columns],
      ([side, label, *(a[k] for k in columns)]
       for (side, label), a in [*(((s, "all"), v) for s, v in totals.items()), *stats.items()]))
write("visits", ["variant", "previous_scope", "previous_end", "next_scope",
                 "next_in_component", "count"],
      ([*k, v] for k, v in sorted(visits.items())))
write("pending", ["wave", "equations", "same_ports", "count"],
      ([*k, v] for k, v in graphs.most_common()))
