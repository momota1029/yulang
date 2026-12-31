"""Three sessions, 16 warm-ups then six groups of 16. Validate every run."""
import csv
from pathlib import Path
from statistics import median
from subprocess import check_output
import sys
from time import perf_counter_ns


def bfs(w):
    dist = [-1]*(w*w)
    dist[0] = 0
    queue = [0]
    head = total = 0
    while head < len(queue):
        c = queue[head]
        head += 1
        d = dist[c]
        total += d
        x, y = c % w, c // w
        for dx, dy in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
            a, b = x+dx, y+dy
            if 0 <= a < w and 0 <= b < w:
                t = b*w+a
                if dist[t] < 0 and not (t*7919 % 10 < 3 and t > 0):
                    dist[t] = d+1
                    queue.append(t)
    return total


def measure(d):
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["engine", "session", "sample", "ns"])
    engines = [
        ("Python", [sys.executable, "-B", __file__, "python"]),
        ("Node", ["node", Path(__file__).with_name("peer.cjs")]),
        ("Rust", [d / "rust", "112"]),
    ]
    for j in range(3):
        for name, cmd in engines[j:] + engines[:j]:
            lines = check_output(cmd, text=True, timeout=30).splitlines()
            assert len(lines) == 224
            for i, (v, ns) in enumerate(zip(lines[::2], lines[1::2])):
                assert int(v) == 24360 and int(ns) > 0
                writer.writerow([name, j, i, ns])


def report(p):
    data = list(csv.DictReader(p.open()))
    assert len(data) == 3*3*112
    print("engine median_us min_us max_us")
    for k in ["Python", "Node", "Rust"]:
        times = []
        for j in range(3):
            rows = [r for r in data if r["session"] == str(j) and r["engine"] == k]
            assert [int(r["sample"]) for r in rows] == list(range(112))
            ns = [int(r["ns"]) for r in rows]
            times.append(median(median(ns[i:i+16]) for i in range(16,112,16))/1000)
        print(k, median(times), min(times), max(times))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    path = Path(sys.argv[1])
    if sys.argv[1] == "python":
        for _ in range(112):
            start = perf_counter_ns()
            answer = bfs(80)
            ns = perf_counter_ns() - start
            print(answer)
            print(ns)
    elif path.is_dir():
        measure(path.resolve())
    else:
        report(path)
