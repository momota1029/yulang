"""Instrument a disposable baseline worktree or summarize its operator inputs."""
import json
from pathlib import Path
import sys


PROBE = """        {
            let mut seen = vec![false; edges.len()];
            let mut todo: Vec<_> = self.operators.iter().flat_map(|&(a, b, _)| [a, b])
                .chain(self.comparisons.iter().flat_map(|&(a, b, _)| [a, b])).collect();
            let mut used = 0;
            let mut count = 0;
            while let Some(i) = todo.pop() {
                if !std::mem::replace(&mut seen[i], true) {
                    used += 1;
                    count += edges[i].len();
                    todo.extend_from_slice(&edges[i]);
                }
            }
            let full = edges.iter().map(|p| p.len()).sum::<usize>();
            eprintln!("OP {} {} {} {} {} {} {}", edges.len(), used, full, count,
                self.operators.len(), self.comparisons.len(), divisions.len());
        }
"""


def instrument(worktree):
    path = worktree / "crates/yu-core/src/effect/nominal/syntax/script/rows/graph/operators.rs"
    source = path.read_text()
    marker = "        let scc = partition(&edges, std::iter::empty());"
    if source.count(marker) != 1 or PROBE in source:
        raise ValueError("Expected an unmodified baseline")
    path.write_text(source.replace(marker, PROBE + marker))


def summarize(log):
    keys = ("ports", "used", "edges", "upstream", "operators", "comparisons", "divisions")
    rows = [list(map(int, line.split()[1:])) for line in log.read_text().splitlines()
            if line.startswith("OP ")]
    counts = dict(zip(keys, map(sum, zip(*rows, strict=True)), strict=True))
    return dict(task=log.stem.removeprefix("probe-"), partitions=len(rows),
                full_scans=sum(2 * (r[4] + r[5]) >= r[0] for r in rows), **counts)


if __name__ == "__main__":
    if sys.argv[1] == "--instrument":
        instrument(Path(sys.argv[2]))
    else:
        for arg in sys.argv[1:]:
            print(json.dumps(summarize(Path(arg))))
