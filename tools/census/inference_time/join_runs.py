"""Join timings, diagnostics and syntax coverage, checking every input key."""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import re

from measure import cases


def indexed(records):
    rows = {}
    for row in records:
        name = row["file"]
        if name in rows:
            raise ValueError(f"duplicate input {name}")
        rows[name] = row
    return rows


def read(path):
    with path.open() as source:
        return indexed(map(json.loads, source))


def save(path, rows):
    with path.open("w", newline="") as output:
        writer = csv.DictWriter(output, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def summary(message):
    text = " ".join((message or "").split())
    text = re.sub(r"/[^ ]*/corpus/", "", text)
    return re.sub(r"/[^ ]*/([^/ ]+\.yu)", r"\1", text)[:250]


def baseline(old):
    return dict(y2=old["status"], y2_cache=old.get("route"),
                y2_build_poly_ns=old.get("build_poly"), y2_vm_ns=old.get("vm_eval"),
                y2_execute_ns=old.get("runtime_execute"),
                y2_detail="timeout 8s" if old["status"] == "timeout" else summary(old.get("error")))


def fixed(root, y2, features):
    raw = cases(root / "fixed-release")
    runs = read(root / "runtime.jsonl")
    with (root / "timing.csv").open() as source:
        timings = indexed(csv.DictReader(source))
    with features.open() as source:
        lean = indexed(csv.DictReader(source, delimiter="\t"))
    for table in runs, timings, lean, y2:
        if raw.keys() != table.keys() or len(table) != 610:
            raise ValueError(f"corpus mismatch ({len(table)}): {raw.keys() ^ table.keys()}")
    rows = []
    for name, result in sorted(raw.items()):
        run, time, proof, old = runs[name], timings[name], lean[name], y2[name]
        if old["host"] != run["host"] or time["candidate"] != result["status"]:
            raise ValueError(name)
        reason = result["cause"] if result["status"] != "ok" else ""
        rows.append(dict(file=name, host=run["host"], base=time["base"],
                         base_infer_ns=time["base_ns"], check=result["status"],
                         infer_ns=time["candidate_ns"], delta_reason=time["reason"],
                         largest_increase=time["largest_increase"], diagnostic=summary(reason),
                         changes=time["improvements"], approved=time["expected_diagnostic"],
                         run=run["status"], run_ns=run.get("run_ns"),
                         run_detail=summary(run.get("error")) if run["status"] != "error" else "",
                         **baseline(old), lean_syntax=proof["status"],
                         possible=proof["possible"], gaps=proof["gaps"]))
    return rows


def diagnostic_output(row, stream):
    """Keep the original streams of negative cases, including any leaked output."""
    if row["positive"] or stream not in row:
        return ""
    directory = Path(row["file"]).parents[1]
    text = row[stream].replace(str(directory) + "/", "")
    return json.dumps(text, ensure_ascii=False)


def demo(root, y2, fixtures):
    records = json.loads((root / "demo/results.json").read_text())
    rows = []
    seen = set()
    used = set()
    for row in records:
        origin, name = row["origin"], row["name"]
        key = "main__tests_yulang_regressions_runtime/" + name
        if origin == "playground":
            key = "playground/" + name
            old = {"status": "new_set"}
        elif origin == "fixture":
            old = fixtures[key]
            used.add(key)
        else:
            old = y2[key]
        if key in seen or old.get("host", row["host"]) != row["host"]:
            raise ValueError(key)
        seen.add(key)
        rows.append(dict(file=name, source=origin, host=row["host"], normal=row["positive"],
                         normal_y2=row["y2_positive"], typed=row["typed"], status=row["status"],
                         cause=summary(row["cause"]) if row["status"] != "ok" else "",
                         stdout_exact=row.get("stdout_exact"), diagnostic_match=row.get("diagnostic_exact"),
                         negative_stdout=diagnostic_output(row, "run"),
                         negative_stderr=diagnostic_output(row, "run_err"),
                         infer_ns=row.get("infer_ns"), run_ns=row.get("run_ns"), **baseline(old)))
    if len(rows) != 139 or used != fixtures.keys():
        raise ValueError("incomplete demo or fixture set")
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("root", "y2", "fixtures", "features", "out"):
        p.add_argument(arg, type=Path)
    args = p.parse_args()
    old = read(args.y2)
    data = fixed(args.root, old, args.features)
    gate = demo(args.root, old, read(args.fixtures))
    args.out.mkdir(parents=True, exist_ok=True)
    for key, rows in [("execution", data), ("demo", gate)]:
        save(args.out / (key + ".csv"), rows)
        print(key, Counter(r.get("run", r.get("status")) for r in rows))


if __name__ == "__main__":
    main()
