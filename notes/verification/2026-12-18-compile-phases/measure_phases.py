"""Profile standard inspect_at, excluding source I/O, process startup and the VM."""
import importlib.util
import json
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile

from profile_build import METHODS, PHASES


def inputs():
    path = Path(__file__).parents[1] / "2026-12-18-role-at-use/measure_roles.py"
    spec = importlib.util.spec_from_file_location("roles", path)
    roles = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(roles)
    docs = roles.inputs()
    return {
        "paper": docs["paper"],
        "text": docs["text"],
        "bindings": "my scale x y = if x < y: 2 * x + y else: x - y\n" + "".join(
            f"my item{i} = scale {i} {1000-i}\n" for i in range(1000)),
    }


def measure(binary, visits=False):
    with tempfile.TemporaryDirectory() as temp, subprocess.Popen(
        [binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
    ) as process:
        for label, source in inputs().items():
            path = Path(temp) / (label + ".yu")
            path.write_text(source)
            results = []
            for trial in range(1 if visits else 4):
                print(path, file=process.stdin, flush=True)
                reply, stats = json.loads(process.stdout.readline())
                if "Ok" not in reply:
                    raise ValueError(label, reply)
                if not trial:
                    expected = reply
                elif reply == expected:
                    results.append(stats)
                else:
                    raise ValueError(label, "different public type")
            print(label, path.stat().st_size)
            if visits:
                for key, row in stats.items():
                    print(f"{key:16} {row['total']:6} {row['distinct']:6}")
                continue
            report(results)
            if "bodies" in results[0]:
                by_body(results)
        process.stdin.close()
        if process.wait(timeout=10) != 0:
            raise ValueError("profiling failed")


def by_body(results):
    # Offsets identify a position in the defining file. Imported code may
    # have an offset in common with a definition in the entry script.
    samples = [s["bodies"] for s in results]
    rows = []
    for key in samples[0]:
        calls = [s[key][0] for s in samples]
        ns = [s[key][1] for s in samples]
        rows.append((median(ns), min(ns), max(ns), median(calls), int(key)))
    for mid, low, high, count, offset in sorted(rows, reverse=True)[:20]:
        print(f"body {offset:6} {count:5} {mid/1e6:7.3f} {low/1e6:7.3f} {high/1e6:7.3f}")


def report(results):
    rows = []
    [phases] = [names for names in (METHODS, PHASES)
                if all(len(s["ns"]) == len(s["calls"]) == len(names) for s in results)]
    for i, phase in enumerate(phases):
        calls = {s["calls"][i] for s in results}
        ns = [s["ns"][i] for s in results]
        if max(ns):
            rows.append((phase, ns, sorted(calls)))
    rows.sort(key=lambda row: -median(row[1]))
    rows.insert(0, ("Total", [sum(s["ns"]) for s in results], [1]))
    if phases is PHASES:
        other = [
            sum(n for p, n in zip(PHASES, s["ns"], strict=True) if p not in {"Inference", "Solve"})
            for s in results
        ]
        rows.insert(1, ("Outside", other, []))
    for phase, ns, calls in rows:
        print(f"{phase:12} {median(ns)/1e6:8.3f} {min(ns)/1e6:8.3f} {max(ns)/1e6:8.3f}", *calls)


if __name__ == "__main__":
    measure(Path(sys.argv[1]).resolve(), visits="--visits" in sys.argv)
