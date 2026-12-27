"""Interleave two release library probes, or verify the separate Callgrind runs."""
from pathlib import Path
import subprocess
import sys

root = Path(sys.argv[1])
versions = ("before", "after")


def paired():
    processes = {}
    try:
        for version in versions:
            processes[version] = subprocess.Popen(
                ["taskset", "-c", "8", root / f"probe-{version}"],
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
            )
        for series, order in enumerate([versions, versions[::-1]], 1):
            for sample in range(4):
                for version in order:
                    proc = processes[version]
                    print(sample, file=proc.stdin, flush=True)
                    fields = proc.stdout.readline().split()
                    assert len(fields) == 4 and int(fields[0]) == sample
                    print("ns", series, version, *fields)
    finally:
        for proc in processes.values():
            proc.stdin.close()
            assert proc.wait() == 0


def instructions():
    for version in versions:
        prefix = root / f"open-ir-{version}"
        stamps = [line.split() for line in prefix.with_suffix(".clocks").read_text().splitlines()]
        assert len(stamps) == 24 and len({row[0] for row in stamps}) == 1
        times = [int(row[1]) for row in stamps]
        lines = prefix.with_suffix(".log").read_text().splitlines()
        assert len(lines) == 4
        for sample, line in enumerate(lines):
            start = sample * 6
            assert list(map(int, line.split())) == [
                sample, *(times[j+1] - times[j] for j in range(start, start+6, 2))
            ]
            if sample:
                counts = []
                for i in range(3*sample-2, 3*sample+1):
                    data = prefix.with_suffix(f".cg.{i}").read_text().splitlines()
                    count, = [int(x.split()[1]) for x in data if x.startswith("summary:")]
                    counts.append(count)
                print("Ir", 1, version, sample, *counts)


if sys.argv[2] == "time":
    paired()
else:
    assert sys.argv[2] == "ir"
    instructions()
