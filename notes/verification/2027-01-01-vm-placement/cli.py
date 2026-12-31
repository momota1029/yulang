"""CLI, one Linux process per sample, including launch and captured output."""
import csv
import os
from pathlib import Path
import resource
import subprocess
import sys
from time import perf_counter_ns

cases = "paths/pair paths/resume cases/overlap repeated/fold control/knapsack control/wordcount".split()


def run(exe, src, answer):
    a = resource.getrusage(resource.RUSAGE_CHILDREN)
    t = perf_counter_ns()
    job = subprocess.run([exe, "run", src], capture_output=True, check=True)
    dt = perf_counter_ns() - t
    b = resource.getrusage(resource.RUSAGE_CHILDREN)
    assert job.stdout == answer and not job.stderr, (exe, src, job.stdout, job.stderr)
    return dt, round(1e9 * ((b.ru_utime + b.ru_stime) - (a.ru_utime + a.ru_stime))), b.ru_minflt - a.ru_minflt, b.ru_majflt - a.ru_majflt


def measure(root, variant, label):
    assert os.environ['YUAMI_CACHE'] == 'off' and len(os.sched_getaffinity(0)) == 1
    folder = root / variant
    binaries = [folder / 'yuami', folder / ('yuami-' + label)]
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow('case session sample first base_ns jit_ns base_cpu_ns jit_cpu_ns base_minor jit_minor base_major jit_major'.split())
    for session in range(3):
        for k, path in enumerate(cases if session % 2 == 0 else reversed(cases)):
            src = root / 'inputs' / (path + '.yu')
            answer = {'control/knapsack': b'1180\n', 'control/wordcount': b'8250\n'}.get(path)
            if answer is None:
                answer = src.with_suffix('.out').read_bytes()
            for sample in range(7):
                first = (session+k+sample) % 2
                values = {i: run(binaries[i], src, answer) for i in [first, 1-first]}
                writer.writerow([src.stem, session, sample, ('base', 'jit')[first],
                                 *(x for pair in zip(values[0], values[1]) for x in pair)])


if __name__ == '__main__':
    measure(Path(sys.argv[1]).resolve(), sys.argv[2], sys.argv[3])
