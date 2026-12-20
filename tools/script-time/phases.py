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
STAGES = ("other", "csv", "center", "store", "bounds", "batch", "qr", "get", *WEIGHTED, "evaluate", "empty")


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


def parse(lines, repeats, n):
    weighted = 4 * n
    blocks = 5 * ((n + 127) // 128)
    expected = dict(other=n + weighted + blocks, csv=n, center=n, store=n, bounds=n,
                    batch=n + weighted, qr=blocks, get=weighted, score=weighted,
                    decay=weighted, rhs=weighted, scale=weighted, evaluate=1, empty=n + weighted)
    records = []
    for line in lines:
        sample, mode, total, *fields = line.split()
        record = dict(sample=int(sample), mode=mode, ns=int(total))
        if mode == "marked":
            parts = dict(zip(STAGES, map(int, fields[::2]), strict=True))
            counts = dict(zip(STAGES, map(int, fields[1::2]), strict=True))
            if counts != expected or sum(parts.values()) != record["ns"]:
                raise ValueError(f"inconsistent trace: {line}")
            record.update(phase_ns=parts, visits=counts)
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
    parser.add_argument("--check", action="store_true",
                        help="validate one partial batch without reporting times")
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
                   str(len(STAGES)), str(repeats), train, test]
        output = subprocess.check_output(command, text=True, timeout=540)
        check_fit({name: directory / name for name in ("original", "marked")})
        records = parse(output.splitlines(), repeats, 96 if args.check else 12288)
        if args.check:
            print("partial batch, visit counts and known fit verified")
            return
        for record in records:
            print(json.dumps(dict(cpu=args.cpu, **record)))
        report(records)


if __name__ == "__main__":
    main()
