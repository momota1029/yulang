"""Compare the two schedules in one compiler. Build with count.patch first."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def check(cli, name, source):
    result = subprocess.run(
        [cli, "check", source], capture_output=True, text=True,
        env=dict(os.environ, YUAMI_CACHE="off"), timeout=180,
    )
    if result.returncode:
        raise RuntimeError(source, result.returncode, result.stderr[-1000:])
    counts = [0] * 16
    for line in result.stderr.splitlines():
        tag, *fields = line.split()
        data = list(map(int, fields))
        if tag == "CAP":
            counts[0] += 1
            for i, value in enumerate(data, 1):
                counts[i] += value
        elif tag == "CUT":
            counts[7] += 1
            counts[8] += data[1] > 0
            counts[9] += data[0]
            counts[10] += data[1]
        elif tag == "LOW":
            counts[11] += data[0]
            counts[12] += data[1]
        elif tag == "TABLE":
            counts[13] += 1
            counts[14] += data[0]
            counts[15] += data[1]
        else:
            raise RuntimeError(line)
    if not counts[0]:
        raise RuntimeError("missing upper trace, build the CLI with count.patch")
    print(name, *counts, sep="\t", flush=True)


def edits(n):
    yield "our edit &doc key ="
    yield "    my a0 = key"
    for i in range(1, n):
        yield f"    my a{i} = a{i-1}"
    for _ in range(n):
        yield f'    &doc[a{n-1}] = "a"'
    yield '    &doc[0..<1] = "b"'
    yield 'my $s = "xx"'
    yield "edit &s (1..<2)"
    yield "say $s"


if __name__ == "__main__":
    cli, = sys.argv[1:]
    print("input", "passes", "old_seeds", "seeds", "old_pops", "pops",
          "old_reads", "reads", "cuts", "avoided", "ports", "avoided_ports",
          "old_visits", "direct_visits", "tables", "vertices", "edges", sep="\t")
    for path in [
        "notes/verification/2026-12-30-embedded-headers/report.yu",
        "examples/bioc/pcatools.yu",
        "examples/stats/queue_lengths.yu",
        "examples/stats/stationarity.yu",
        "examples/yumark_article/en/main.yu",
        "examples/yumark_statistics/sunlight/main.yu",
    ]:
        check(cli, path, path)
    with TemporaryDirectory() as temp:
        source = Path(temp) / "edit32.yu"
        source.write_text("\n".join(edits(32)) + "\n")
        check(cli, source.name, source)
