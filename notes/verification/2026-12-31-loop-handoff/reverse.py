"""Counterbalance the case order, retaining the engine labels and checks."""
import importlib.util
from pathlib import Path
import sys
from cases_order import cold, original, extras, more, notes


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('require assertions')
    suite, path = sys.argv[1], Path(sys.argv[2]).resolve()
    if suite == 'reverse':
        job = cold
        job.cases = original + [name for name, _, _ in (*extras(), *more())]
    elif suite == 'reverse_pairs':
        spec = importlib.util.spec_from_file_location(
            'rows', notes / '2026-12-31-branch-rows' / 'compare.py')
        job = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(job)
    else:
        raise ValueError(suite)
    job.cases = job.cases[::-1]
    job.measure(path) if path.is_dir() else job.report(path)
