"""Repeat the timing phase on all inputs with longer batches for small scripts."""
from contextlib import ExitStack
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "2026-12-26-script-compile"))
from compare import INPUTS, compiler, run


def recheck(before, after):
    with ExitStack() as stack:
        pair = [(name, stack.enter_context(compiler(build / "time")))
                for name, build in [("before", before), ("after", after)]]
        for (mode, path, _), count in zip(INPUTS, [1, 1, 1, 8, 500], strict=True):
            expected = None
            for sample in range(6):
                order = reversed(pair) if sample % 2 else pair
                for pos, (build, child) in enumerate(order):
                    result, cpu, wall = run(child, mode, path, count)
                    if expected is not None and result != expected:
                        raise ValueError(f"route or program length changed for {path}")
                    expected = result
                    print(json.dumps(dict(path=path, sample=sample, position=pos,
                                          build=build, count=count, route=result[0],
                                          words=result[1], cpu_ns=cpu, wall_ns=wall)), flush=True)


if __name__ == "__main__":
    recheck(Path(sys.argv[1]), Path(sys.argv[2]))
