"""Compare two instrumented builds on byte-identical check --types corpora."""
import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import re
import subprocess
import time


# These Y2 negative fixtures used to succeed without publishing any
# names. A different failure (including Unsupported) is still a regression.
UNRELATED_ERROR = "main__tests_yulang_regressions_diagnostics/error_auto_up_no_from.yu"
EXPECTED_DIAGNOSTICS = {
    UNRELATED_ERROR: 'InconsistentTypes',
    "main__tests_yulang_regressions_diagnostics/derive_unknown_via_field.yu":
        'UnknownDeriveField { owner: "point", field: "missing" }',
    "main__tests_yulang_regressions_diagnostics/derive_unsatisfied_field.yu":
        'UnsatisfiedDerive { role: "Eq", owner: "point", field: "value" }',
}


def cases(root):
    records = json.loads((root / "results.json").read_text())
    result = {entry["file"].split("/corpus/", 1)[1]: entry for entry in records}
    if len(result) != len(records):
        raise ValueError("duplicate corpus path")
    return result


# Match the same first primary diagnostic that check_types_census records.
# Excerpts and hints may follow it (or a help message may precede it).
PRIMARY = re.compile(r"^(?!warning: )(.+?):(\d+)\.\.(\d+): (.*)$", re.MULTILINE)


def diagnostic(match):
    if match is None:
        return None
    source, start, end, message = match.groups()
    return Path(source).resolve(), start, end, message


def request(process, file, expected):
    print(file, file=process.stdin, flush=True)
    line = process.stdout.readline()
    if not line:
        raise RuntimeError(f"probe stopped at {file}")
    output, stats = json.loads(line)
    error = None
    if expected["status"] in ("ok", "ok_ellipsis"):
        correct = output.get("Ok") == expected["out"]
    else:
        primary = output.get("Err")
        actual = diagnostic(PRIMARY.fullmatch(primary)) if isinstance(primary, str) else None
        wanted = diagnostic(PRIMARY.search(expected.get("err", "")))
        correct = actual is not None and actual == wanted
        if correct:
            _, start, end, message = actual
            error = f"{start}..{end}: {message}"
    if not correct:
        raise ValueError((file, expected, output))
    return stats, error


def public_outcome(key, baseline, candidate):
    """Keep approved negative fixtures separate from newly displayed types."""
    cause = EXPECTED_DIAGNOSTICS.get(key)
    # The error annotation is the approved failure site. The same
    # generic type error in its callee would be a different regression.
    span = r"172\.\.180" if key == UNRELATED_ERROR else r"[0-9]+\.\.[0-9]+"
    path = candidate.get("file", "")
    if (cause and baseline["status"] == "ok" and baseline["out"] == ""
            and candidate["status"] == "error" and candidate.get("out") == ""
            and candidate.get("rc") == 1 and candidate.get("cause") == cause
            and path.endswith("/corpus/" + key)
            and re.fullmatch(re.escape(path) + ":" + span + ": " + re.escape(cause),
                             candidate.get("err", ""))):
        return {"expected_diagnostic": cause}
    changes = _type_changes(key, baseline, candidate)
    return {"improvements": changes} if changes else {}


def public_changes(key, baseline, candidate):
    """Validate the outcome and return only whole-type improvements."""
    return public_outcome(key, baseline, candidate).get("improvements", [])


def _type_changes(key, baseline, candidate):
    if baseline["status"] not in ("ok", "ok_ellipsis"):
        return []
    if candidate["status"] not in ("ok", "ok_ellipsis"):
        raise ValueError(f"regression: {key}")
    before, after = baseline["out"], candidate["out"]
    if before == after and baseline["status"] == candidate["status"]:
        return []
    old, new = before.split("\n"), after.split("\n")
    if baseline["status"] != "ok_ellipsis" or len(old) != len(new):
        raise ValueError(f"regression: {key}")
    changes = []
    for index, (left, right) in enumerate(zip(old, new), 1):
        if left == right:
            continue
        name, sep, ty = left.partition(": ")
        prefix = name + sep
        replacement = right[len(prefix):]
        if not (name and sep and ty == "…" and right.startswith(prefix)
                and replacement.strip() == replacement and replacement and "…" not in replacement):
            raise ValueError(f"regression: {key}:{index}: {left!r} -> {right!r}")
        changes.append({"line": index, "name": name, "before": ty, "after": replacement})
    status = "ok_ellipsis" if any(s.rstrip().endswith("…") for s in new) else "ok"
    if not changes or candidate["status"] != status:
        raise ValueError(f"inconsistent census status: {key}")
    return changes


def recorded_input(root, key, expected):
    """Use the census's input spelling, including paths inside diagnostics."""
    selected = root / "corpus" / key
    recorded = Path(expected["file"])
    if recorded.resolve() != selected.resolve():
        raise ValueError(f"census input path differs: {key}")
    return recorded


def compare(args):
    roots = [args.base, args.candidate]
    baseline, current = map(cases, roots)
    if baseline.keys() != current.keys():
        raise ValueError("input sets differ")
    outcomes = {}
    for key, entry in baseline.items():
        if (roots[0] / "corpus" / key).read_bytes() != (roots[1] / "corpus" / key).read_bytes():
            raise ValueError(f"different input: {key}")
        outcomes[key] = public_outcome(key, entry, current[key])
        if outcomes[key]:
            print(key, json.dumps(outcomes[key], ensure_ascii=False))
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
                    expected = (baseline, current)[side][key]
                    file = recorded_input(roots[side], key, expected)
                    stats, error = request(probes[side], file, expected)
                    if not trial:
                        diagnostics[side] = error
                    else:
                        if error != diagnostics[side]:
                            raise ValueError((key, error, diagnostics[side]))
                        samples[side].append(stats)
            item = {"file": key, "status": [baseline[key]["status"], current[key]["status"]],
                    "samples": samples, "diagnostics": diagnostics}
            item.update(outcomes[key])
            print(json.dumps(item, ensure_ascii=False, separators=(",", ":")), file=output, flush=True)
        print(len(baseline), "inputs", round(time.monotonic() - started, 2), "s")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("bin", "base", "candidate", "output"):
        parser.add_argument(name, type=Path)
    compare(parser.parse_args())
