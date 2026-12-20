"""Attribute one complete fit to non-overlapping regions of example 22."""
import argparse
import json
import statistics
import subprocess
import sys
import tempfile
import textwrap
from pathlib import Path

from compare import RUNS, check_fit, compile_worker, training_files

EXAMPLE = Path(__file__).resolve().parents[2] / "examples/22_variable_fit.yu"
WEIGHTED = ("score", "decay", "rhs", "scale")
STAGES = ("other", "csv", "center", "store", "bounds", "batch", "qr", "get", *WEIGHTED, "loss", "revisit", "evaluate", "empty")


def marker(stage):
    code = chr(ord("A") + STAGES.index(stage))
    return f'std::io::console::out::write "@{code}"'


def instrument(source):
    header, body = source.split("my run_fit() =\n")
    body, call = body.rsplit("\nrun_fit()", 1)
    marked = instrument_body(textwrap.dedent(body))
    return header + "my run_fit() =\n" + textwrap.indent(marked, "    ") + "\nrun_fit()" + call


def instrument_body(source):
    # Keep the real example as the only implementation. Fail on edited
    # boundaries instead of silently attributing work to the wrong block.
    def before(line, stage, condition=""):
        nonlocal source
        key = "\n" + line + "\n"
        if source.count(key) != 1:
            raise ValueError(f"expected one line: {line!r}")
        indent = line[:len(line) - len(line.lstrip())]
        source = source.replace(key, f"\n{indent}{condition}{marker(stage)}{key}")

    before("                my (x,y,label) = read $expected row", "csv", "if not testing: ")
    before("    my origin = if width == 0: raw else: anchor", "center")
    before("        std::io::float_rows::push (table, [label*1.0] + x)", "store")
    before("    my n = builtin::length x", "bounds")
    before("    (add_row (r,pending) (x + [y,b]), origin, next)", "batch")
    before("            case std::io::float_rows::get (table,i):", "get")
    before("        my old = loss_at (predict beta x) positive", "loss")
    from_text = "    my from_text acc (raw,_,label) ="
    call = "f acc (centered origin raw) (label == 1)"
    before(f"{from_text} {call}", "revisit")
    source = source.replace(f"{from_text} {call}",
                            f'{from_text}\n        {marker("center")}\n        {call}')
    before("    my score = predict beta x", "score")
    before("    my q = decay: 0.5*magnitude score", "decay")
    before("    my w = q/(1.0+q*q)", "rhs")
    before(r"    my row = x.map (\a -> w*a)", "scale")
    before("    add_row r (row + [rhs])", "batch")
    # Two adjacent writes estimate the cost of one timed interval.
    test = "    if builtin::length rows == 128: (qr_update factor rows, empty_rows)"
    before(test, "empty")
    before(test, "other")
    before("my ((error,loss,tn,fp,fn,tp),omitted_test) = scan test true p "
           "(0.0,0.0,0,0,0,0) evaluate", "evaluate")
    # Time both full and partial updates. End the region before solving.
    anchor = "my add_row (factor, pending) (row: list float) ="
    if source.count(anchor) != 1 or source.count("qr_update factor ") != 2:
        raise ValueError("expected one add_row and two QR call sites")
    helper = f"""my measured_qr factor rows =
    {marker("qr")}
    my updated = qr_update factor rows
    {marker("other")}
    updated
"""
    return source.replace("qr_update factor ", "measured_qr factor ").replace(anchor, helper + anchor)


def parse(lines, repeats, n, storage, *, backtrack=False):
    updates = 11 if backtrack else 4
    weighted = updates * n
    blocks = (1 + updates) * ((n + 127) // 128)
    records = []
    for line in lines:
        sample, mode, total, *fields = line.split()
        record = dict(sample=int(sample), mode=mode, ns=int(total), storage=storage)
        if mode == "marked":
            parts = dict(zip(STAGES, map(int, fields[::2]), strict=True))
            counts = dict(zip(STAGES, map(int, fields[1::2]), strict=True))
            # Loss backtracking makes a data-dependent number of full passes.
            # Count each independently at revisit and at the per-row loss.
            loss_scans = counts["revisit"] - updates
            if (backtrack and loss_scans < 2) or (not backtrack and loss_scans):
                raise ValueError(f"unexpected loss passes: {line}")
            revisit = (updates + loss_scans) * n
            cache = storage == "cache"
            text_rows = n if cache else n + revisit
            expected = dict(other=n + weighted + blocks, csv=text_rows, center=text_rows,
                            store=n if cache else 0, bounds=n,
                            batch=n + weighted, qr=blocks, get=revisit if cache else 0,
                            score=weighted, decay=weighted, rhs=weighted, scale=weighted,
                            loss=loss_scans * n, revisit=updates + loss_scans,
                            evaluate=1, empty=n + weighted)
            if counts != expected or sum(parts.values()) != record["ns"]:
                raise ValueError(f"inconsistent trace: {line}")
            record.update(phase_ns=parts, visits=counts,
                          scans=dict(csv=text_rows // n, get=counts["get"] // n,
                                     weighted=updates, loss=loss_scans))
        records.append(record)
    order = [(i, mode) for i in range(repeats + 1) for mode in
             (("marked", "original") if i % 2 else ("original", "marked"))]
    if [(r["sample"], r["mode"]) for r in records] != order:
        raise ValueError("incomplete or out-of-order sample pairs")
    return records


def report(records):
    def show(label, values, ns=False, suffix=""):
        low, mid, high = min(values), statistics.median(values), max(values)
        unit, divisor = ("ns", 1) if ns else ("ms", 1e6)
        print(f"{label:16} {mid/divisor:9.3f} ({low/divisor:.3f}–{high/divisor:.3f}) {unit}{suffix}",
              file=sys.stderr)

    original = [r["ns"] for r in records if r["mode"] == "original" and r["sample"]]
    marked = [r for r in records if r["mode"] == "marked" and r["sample"]]
    show("original", original)
    show("marked", [r["ns"] for r in marked])
    show("paired delta", [r["ns"] - t for r, t in zip(marked, original, strict=True)])
    show("empty interval", [r["phase_ns"]["empty"] / r["visits"]["empty"] for r in marked], ns=True)

    def region(label, keys):
        # Form a total and its fraction *within* each run before summarizing.
        values = [sum(r["phase_ns"][k] for k in keys) for r in marked]
        share = statistics.median(x / r["ns"] for x, r in zip(values, marked, strict=True))
        show(label, values, suffix=f"  {share:6.2%}")

    for name in STAGES:
        region(name, [name])
    region("weighted total", WEIGHTED)
    region("weighted + csv", (*WEIGHTED, "csv"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("release", type=Path)
    parser.add_argument("--cpu", type=int, default=8)
    parser.add_argument("--compare", action="store_true",
                        help="interleave reuse and --reread and compare their complete output")
    parser.add_argument("--check", action="store_true",
                        help="validate partial batches and loss backtracking without reporting times")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        train, test = training_files(directory)
        repeats = 0 if args.check else RUNS
        if args.check:
            train.write_bytes(b"".join(train.read_bytes().splitlines(keepends=True)[:96]))
        script = directory / "marked.yu"
        script.write_text(instrument(EXAMPLE.read_text()))
        worker = directory / "phases"
        compile_worker(args.release, worker, "phases.rs")
        command = ["taskset", "-c", str(args.cpu), worker, script,
                   str(len(STAGES)), str(repeats), str(args.compare).lower(), train, test]
        datasets = [96 if args.check else 12288]
        if args.check:
            # Same loss-increasing full step as streaming_fit.rs.
            extreme = directory / "extreme.csv"
            rows = [f"{x},{2*x+1},{int(i < yes)}\n"
                    for x, yes, no in [(-99, 1, 0), (-3, 94, 1), (-2, 7, 1), (27, 0, 1)]
                    for i in range(yes + no)]
            extreme.write_text("".join(rows))
            datasets.append(len(rows))
            command.extend([extreme, extreme])
        output = subprocess.check_output(command, text=True, timeout=480)
        check_fit({name: directory / name for name in ("original", "marked")})
        storage_modes = ["cache", "reread"] if args.compare else ["cache"]
        groups = {(i, mode): [] for i in range(len(datasets)) for mode in storage_modes}
        for line in output.splitlines():
            dataset, storage, fields = line.split(maxsplit=2)
            groups[int(dataset), storage].append(fields)
        for (dataset, storage), lines in groups.items():
            records = parse(lines, repeats, datasets[dataset], storage, backtrack=dataset == 1)
            if args.check:
                print(storage, "verified", records[-1]["scans"])
                continue
            print(storage, file=sys.stderr)
            for record in records:
                print(json.dumps(dict(cpu=args.cpu, **record)))
            report(records)


if __name__ == "__main__":
    main()
