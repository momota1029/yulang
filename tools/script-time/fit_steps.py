"""Separate VM and example changes on the same example 22 training files."""
import argparse
import json
import tempfile
from pathlib import Path

from compare import check_fit, collect, compile_worker, training_files
from fields import fixtures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("previous", type=Path, help="previous 22_variable_fit.yu")
    parser.add_argument("baseline", type=Path, help="previous VM release directory")
    parser.add_argument("intermediate", type=Path, help="VM with packed map support")
    parser.add_argument("candidate", type=Path, help="VM with both optimizations")
    parser.add_argument("--cpu", type=int, default=8)
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        paths = training_files(root)
        binaries = {}
        arguments = {}
        for name, lib, script in [
            ("baseline", opts.baseline, [opts.previous]),
            ("map", opts.intermediate, [opts.previous]),
            ("series", opts.intermediate, []),
            ("candidate", opts.candidate, []),
        ]:
            binaries[name] = root / name
            compile_worker(lib, binaries[name], "fit.rs")
            arguments[name] = [*paths, *script]

        records = collect(binaries, opts.cpu, ["fit"], 1, arguments, peak_rss=True)
        for name in ("map", "series", "candidate"):
            check_fit({"baseline": binaries["baseline"], name: binaries[name]})
        # Hold the reader fixed and compare just the last VM change.
        cases, args = fixtures(root, crlf=True)
        readers = {}
        for name, lib in [("series", opts.intermediate), ("candidate", opts.candidate)]:
            readers[name] = root / f"fields-{name}"
            compile_worker(lib, readers[name], "fields.rs")
        records.extend(collect(readers, opts.cpu, cases, 1, args))
        for record in records:
            print(json.dumps(record))


if __name__ == "__main__":
    main()
