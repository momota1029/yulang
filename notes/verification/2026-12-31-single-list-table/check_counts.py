"""Check the per-program claims in the single-table experiment."""

import runpy
import sys
from pathlib import Path

earlier = Path(__file__).resolve().parents[1] / "2026-12-31-direct-ports"
load = runpy.run_path(str(earlier / "check_counts.py"))["load"]


def check(prior, updated):
    extra = {"extra_roots", "extra_insert", "extra_entry", "extra_join"}
    names = {name for name, _ in prior}
    assert len(names) == 43
    assert set(updated) == (
        {key for key in prior if key[1] not in extra}
        | {(name, "wide") for name in names}
    )
    for name in names:
        assert updated[name, "wide"] == (0, 0)
        old, new = prior[name, "roots"], updated[name, "roots"]
        lost = prior[name, "extra_roots"]
        assert tuple(a - b for a, b in zip(old, new)) == lost, name
        for former, kept in [
            ("extra_roots", "owners"),
            ("extra_insert", "insert"),
            ("extra_entry", "entry"),
            ("extra_join", "joins"),
        ]:
            before, after = prior[name, former], updated[name, kept]
            assert before[0] == before[1] <= after[0] == after[1], (name, former)
    for key, value in prior.items():
        if key[1] not in extra and key[1] != "roots":
            assert updated[key] == value, (key, value, updated[key])
    for stage in sorted(extra):
        counts = [prior[name, stage][0] for name in names]
        print(stage, sum(counts), "across", sum(c > 0 for c in counts), "programs")


if __name__ == "__main__":
    check(load(sys.argv[1]), load(sys.argv[2]))
