"""Run from the repository root. Supply two isolated release target directories."""
from contextlib import ExitStack
import json
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile
from compile_scripts import compile_probe, inputs

sys.path.insert(0, "tools/census")
from yumark_article_chapters import fonts


def compare(first, second, pairs):
    groups = [[], []]
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
        work = Path(tmp)
        symbols, math, regular, _, bold = fonts()
        versions = []
        for i, build in enumerate([first, second]):
            binary = work / str(i)
            output = binary.with_suffix(".out")
            compile_probe(build, "authoring.rs", binary, ["yu_core", "mimalloc", "rustybuzz"])
            cmd = [binary, output, symbols, math, regular, bold, *inputs()]
            proc = stack.enter_context(subprocess.Popen(
                cmd, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE))
            stack.callback(proc.terminate)
            assert proc.stdout.readline().strip() == "ready"
            versions.append((proc, output))
        reference = None
        for trial in range(1+pairs):
            for i in (trial % 2, 1 - trial % 2):
                proc, output = versions[i]
                proc.stdin.write("round\n")
                proc.stdin.flush()
                values = json.loads(proc.stdout.readline())
                actual = output.read_bytes()
                if reference is None:
                    reference = actual
                assert reference == actual
                if trial:
                    groups[i].append(values)
                    print(trial, i, *values, flush=True)
        for proc, _ in versions:
            proc.stdin.close()
            assert proc.wait(timeout=5) == 0

    def report(name, indices):
        series = [[row[i]/1e6 for row in group for i in indices] for group in groups]
        print(name, *(f"{median(s):.3f} ({min(s):.3f}–{max(s):.3f})" for s in series),
              f"{median(series[1])/median(series[0])-1:+.1%}")

    report("40-scripts", [0])
    for doc, start in [("100-formulas", 1), ("packages", 7)]:
        for k, stage in enumerate(["compile", "run"]):
            report(doc+"-"+stage, [start+k])
            report(doc+"-edit-"+stage, [start+k+2, start+k+4])


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=Path)
    parser.add_argument("second", type=Path)
    parser.add_argument("--pairs", type=int, choices=(3, 5), default=3)
    compare(**vars(parser.parse_args()))
