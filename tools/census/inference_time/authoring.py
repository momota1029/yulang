"""Run from the repository root. Compare two releases using fresh sessions."""
from contextlib import ExitStack
import json
from pathlib import Path
from statistics import median
import subprocess
import tempfile
from compile_scripts import compile_probe, inputs


def pair_order(pairs, balanced=False):
    """First version of each pair, including a single warm-up at index 0."""
    if not balanced:
        return [i % 2 for i in range(1 + pairs)]
    if pairs % 4:
        raise ValueError("balanced order needs a multiple of four pairs")
    # Each version leads once following itself and once following the
    # other version. Include the last run of the warm-up in that count.
    return [0] + [1, 1, 0, 0] * (pairs // 4)


def compare(first, second, pairs, balanced=False, single_process=False):
    import sys
    sys.path.insert(0, "tools/census")
    from yumark_article_chapters import fonts

    order = pair_order(pairs, balanced)
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
        work = Path(tmp)
        symbols, math, regular, _, bold = fonts()
        processes = []
        builds = [second] if single_process else [first, second]
        for i, build in enumerate(builds):
            binary = work / str(i)
            output = binary.with_suffix(".out")
            compile_probe(build, "authoring.rs", binary, ["yu_core", "mimalloc", "rustybuzz", "krilla"],
                          previous=first if single_process else None)
            cmd = [binary, output, symbols, math, regular, bold, *inputs()]
            proc = stack.enter_context(subprocess.Popen(
                cmd, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE))
            stack.callback(proc.terminate)
            assert proc.stdout.readline().strip() == "ready"
            processes.append((proc, output))
        versions = [(*proc, "round\n") for proc in processes]
        if single_process:
            versions.insert(0, (*processes[0], "previous\n"))
        groups = collect(versions, order)
        for proc, _ in processes:
            proc.stdin.close()
            assert proc.wait(timeout=5) == 0

    summarize(groups, order, balanced)


def collect(versions, order):
    groups = [[], []]
    reference = None
    for trial, leader in enumerate(order):
        for i in (leader, 1 - leader):
            proc, output, command = versions[i]
            proc.stdin.write(command)
            proc.stdin.flush()
            values = json.loads(proc.stdout.readline())
            actual = output.read_bytes()
            if reference is None:
                reference = actual
            assert reference == actual
            if trial:
                groups[i].append(values)
                print(trial, i, *values, flush=True)
    return groups


def summarize(groups, order, balanced):
    def report(name, indices):
        series = [[row[i]/1e6 for row in group for i in indices] for group in groups]
        print(name, *(f"{median(s):.3f} ({min(s):.3f}–{max(s):.3f})" for s in series),
              f"{median(series[1])/median(series[0])-1:+.1%}")
        if (len(order) - 1) % 2 == 0:
            # Each edit follows its own pair's actual execution order.
            deltas = {}
            for i, (a, b) in enumerate(zip(*groups, strict=True), 1):
                leader = order[i]
                bucket = f"{leader} first"
                if balanced:
                    bucket += " after self" if leader != order[i - 1] else " after other"
                deltas.setdefault(bucket, []).extend(b[k] - a[k] for k in indices)
            for bucket, values in sorted(deltas.items()):
                print(f"  {bucket}, paired delta {median(values)/1e6:+.3f} ms")

    for name, indices in stages():
        report(name, indices)


def stages():
    yield "40-scripts", [0]
    for doc, start in [("100-formulas", 1), ("packages", 7)]:
        for k, stage in enumerate(["compile", "run"]):
            yield doc+"-"+stage, [start+k]
            yield doc+"-edit-"+stage, [start+k+2, start+k+4]


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=Path, help="baseline target directory or saved libyu_core.rlib in single-process mode")
    parser.add_argument("second", type=Path)
    parser.add_argument("--pairs", type=int, choices=(3, 4, 5, 12), default=3)
    parser.add_argument("--balanced", action="store_true",
                        help="balance first and preceding versions with 4 or 12 pairs")
    parser.add_argument("--single-process", action="store_true",
                        help="link two cores with distinct -C metadata and shared dependencies")
    args = parser.parse_args()
    if args.single_process and not args.first.is_file():
        parser.error("--single-process requires the saved baseline rlib as first argument")
    if args.balanced and args.pairs % 4:
        parser.error("--balanced requires --pairs 4 or --pairs 12")
    compare(**vars(args))
