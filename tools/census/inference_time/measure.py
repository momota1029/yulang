"""Compare two instrumented builds on byte-identical check --types corpora."""
import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import subprocess
import time


def cases(root):
    records = json.loads((root / "results.json").read_text())
    result = {entry["file"].split("/corpus/", 1)[1]: entry for entry in records}
    if len(result) != len(records):
        raise ValueError("duplicate corpus path")
    return result


def request(process, file, expected):
    print(file, file=process.stdin, flush=True)
    line = process.stdout.readline()
    if not line:
        raise RuntimeError(f"probe stopped at {file}")
    output, stats = json.loads(line)
    if expected["status"] in ("ok", "ok_ellipsis"):
        correct = output.get("Ok") == expected["out"]
    else:
        correct = "Err" in output and expected["err"].endswith(output["Err"])
    if not correct:
        raise ValueError((file, expected, output))
    return stats, output.get("Err")


def compare(args):
    roots = [args.base, args.candidate]
    baseline, current = map(cases, roots)
    if baseline.keys() != current.keys():
        raise ValueError("input sets differ")
    for key, entry in baseline.items():
        if (roots[0] / "corpus" / key).read_bytes() != (roots[1] / "corpus" / key).read_bytes():
            raise ValueError(f"different input: {key}")
        if entry["status"].startswith("ok") and any(
                entry[k] != current[key][k] for k in ("status", "out")):
            raise ValueError(f"regression: {key}")
    if hasattr(os, "sched_setaffinity"):
        cpu = max(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        print(f"cpu {cpu}", flush=True)
    with ExitStack() as stack:
        output = stack.enter_context(args.output.open("x"))
        probes = []
        for name in ["base", "candidate"]:
            print(name, (args.bin / (name + ".commit")).read_text().strip())
            child = subprocess.Popen([args.bin / name], stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE, text=True)
            probes.append(stack.enter_context(child))
        started = time.monotonic()
        for index, key in enumerate(sorted(baseline)):
            if time.monotonic() - started > 540:
                raise TimeoutError(key)
            samples = [[], []]
            diagnostics = [None, None]
            # Alternate first runner between pairs and between consecutive inputs.
            for trial in range(4):
                first = (trial + index) % 2
                for side in [first, 1 - first]:
                    stats, error = request(probes[side], roots[side].resolve() / "corpus" / key,
                                    (baseline, current)[side][key])
                    if not trial:
                        diagnostics[side] = error
                    else:
                        if error != diagnostics[side]:
                            raise ValueError((key, error, diagnostics[side]))
                        samples[side].append(stats)
            item = {"file": key, "status": [baseline[key]["status"], current[key]["status"]],
                    "samples": samples, "diagnostics": diagnostics}
            print(json.dumps(item, ensure_ascii=False, separators=(",", ":")), file=output, flush=True)
        print(len(baseline), "inputs", round(time.monotonic() - started, 2), "s")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("bin", "base", "candidate", "output"):
        parser.add_argument(name, type=Path)
    compare(parser.parse_args())
