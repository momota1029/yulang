"""Test a necessary-dependency hypothesis on saved observations only."""
from collections import Counter, defaultdict
from pathlib import Path
import sys

from stats import read, write


def predict(nodes, edges):
    # Nodes are in visit order. No decision, reason, or hit is an input.
    depth = {}
    for key, eligible in nodes:
        targets = edges[key, "read"]
        assert all(t in depth and t < key for t in targets)
        if not eligible:
            depth[key] = 0
            continue
        depth[key] = min((depth[t] + 1 for t in targets if depth[t] is not None),
                         default=None)
    return depth


def compare(folder):
    vertices = read(folder / "vertices.csv")
    links = read(folder / "links.csv")
    results = []
    for case in sorted({v["case"] for v in vertices}, key=int):
        def pos(r, prefix=""):
            return int(r[prefix + "step"]), int(r[prefix + "visit"])

        rows = [v for v in vertices if v["case"] == case]
        edges = defaultdict(set)
        for r in links:
            if r["case"] == case:
                edges[pos(r), r["kind"]].add(pos(r, "to_"))
        nodes = [(pos(r), bool(int(r["eligible"]))) for r in rows]
        depth = predict(nodes, edges)
        assert len(depth) == len(nodes)
        for d in [*range(1 + max(x for x in depth.values() if x is not None)), None]:
            group = [r for r in rows if depth[pos(r)] == d]
            choices = Counter(int(r["choice"]) for r in group)
            assert set(choices) <= {-1, 0, 1, 5}
            # Count distinct directed pairs, including calls to the same owner.
            results.append(dict(
                case=case, distance="remaining" if d is None else d, count=len(group),
                untested=choices[-1], hit=choices[0], guard1=choices[1], guard5=choices[5],
                read_pairs=sum(len(edges[pos(r), "read"]) for r in group),
                marked_call_targets=len({t for r in group for t in edges[pos(r), "call"]
                                         if depth[t] is not None}),
            ))
    write(folder / "dependencies.csv", results)


if __name__ == "__main__":
    compare(Path(sys.argv[1]))
