"""Compare repeated vector conversion and complete example 22 in paired runs."""
import argparse
import json
import tempfile
from pathlib import Path

from compare import check_fit, collect, compile_worker, summarize, training_files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--cpu", type=int, default=8)
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        paths = training_files(root)
        workers = {}
        for name in ("baseline", "candidate"):
            workers[name] = root / name
            compile_worker(getattr(opts, name), workers[name], "fit.rs")
        for case, extra in [("vectors", [Path(__file__).with_name("vector-reuse.yu")]),
                            ("fit", [])]:
            records = collect(workers, opts.cpu, [case], 1, [*paths, *extra], peak_rss=True)
            if case == "fit":
                check_fit(workers)
            else:
                for path in workers.values():
                    assert float(path.with_suffix(".out").read_text()) == 512 * 511 * 2000
            summarize(records, [case])
            for record in records:
                print(json.dumps(record), flush=True)


if __name__ == "__main__":
    main()
