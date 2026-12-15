"""Read measure.py JSON lines and write the per-file timing table."""
import argparse
from collections import Counter
import csv
import json
import re
from statistics import median

PHASES = ["front", "ordered", "general", "open", "closed", "link", "display"]


def summarize(samples):
    calls = samples[0]["calls"]
    counts = samples[0]["constraints"]
    if any(s["calls"] != calls or s["constraints"] != counts for s in samples):
        raise ValueError("work differed between repetitions")
    elapsed = [sum(s["ns"][1:5]) for s in samples] if any(calls[1:3]) else []
    return {
        "median_ns": median(elapsed) if elapsed else "",
        "samples_ns": " ".join(map(str, elapsed)),
        "calls": " ".join(map(str, calls[1:])),
        "constraints": " ".join(map(str, counts)),
        **{phase: median(s["ns"][i] for s in samples) for i, phase in enumerate(PHASES)},
    }


def compare(record):
    a, b = [summarize(s) for s in record["samples"]]
    x, y = record["status"]
    # Both worktrees have different absolute paths for the same module.
    errors = [re.sub(r'"/[^"]*/corpus/', '"corpus/', e or "") for e in record["diagnostics"]]
    result = {"file": record["file"], "base": x, "candidate": y,
              "base_ns": a.pop("median_ns"), "candidate_ns": b.pop("median_ns")}
    result["improvements"] = " | ".join(
        f"{c['line']} {c['name']}: {c['before']} → {c['after']}"
        for c in record.get("improvements", []))
    result["expected_diagnostic"] = record.get("expected_diagnostic", "")
    result["delta_ns"] = ""
    result["largest_increase"] = ""
    reason = "unreached"
    if result["base_ns"] and result["candidate_ns"]:
        delta = result["candidate_ns"] - result["base_ns"]
        result["delta_ns"] = delta
        reason = "no_increase"
        if delta > 0:
            result["largest_increase"] = max(PHASES[1:5], key=lambda p: b[p] - a[p])
            if x != y:
                reason = "status_changed"
            elif errors[0] != errors[1]:
                reason = "diagnostic_changed"
            elif a["calls"].split()[1] != b["calls"].split()[1]:
                reason = "entry_changed"
            # Removal of the initial ordered attempt affects every call.
            # Compare the remaining workload independently of that change.
            elif a["constraints"] != b["constraints"] or a["calls"].split()[2:] != b["calls"].split()[2:]:
                reason = "work_changed"
            else:
                reason = "same_counts"
            first, second = [list(map(int, s["samples_ns"].split())) for s in (a, b)]
            result["overlap"] = "yes" if min(second) <= max(first) else "no"
    result["reason"] = reason
    result.setdefault("overlap", "")
    for name, values in [("base", a), ("candidate", b)]:
        result.update({f"{name}_{k}": v for k, v in values.items()})
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("samples")
    parser.add_argument("csv")
    args = parser.parse_args()
    with open(args.samples) as source:
        records = [compare(json.loads(line)) for line in source]
    with open(args.csv, "x", newline="") as target:
        writer = csv.DictWriter(target, list(records[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(records)
    print(Counter((r["reason"], r["overlap"]) for r in records))
    for pair in sorted(set((r["base"], r["candidate"]) for r in records)):
        group = [r for r in records if (r["base"], r["candidate"]) == pair]
        print(pair, len(group), [sum(r[k] or 0 for r in group) for k in ("base_ns", "candidate_ns")])
