"""Compute dependencies, registered components, and observed port issuance."""
from collections import Counter, defaultdict
from pathlib import Path
import csv, gzip, sys


def closure(seeds, edges):
    touched = set(seeds)
    todo = list(seeds)
    while todo:
        i = todo.pop()
        for j in edges[i]:
            if j not in touched:
                touched.add(j)
                todo.append(j)
    return touched


class Graph:
    def __init__(self):
        self.defs, self.methods = set(), set()
        self.slots, self.schemes = {}, {}
        self.lex, self.edges = defaultdict(set), defaultdict(set)
        self.roots, self.rest = set(), set()
        self.work = defaultdict(Counter)
        self.stack = []
        self.depth = 0
        self.owner = None

    def step(self, op, *args):
        if op == "D":
            d, slot, method = args
            assert d not in self.defs and slot not in self.slots
            self.defs.add(d)
            self.slots[slot] = d
            if int(method):
                self.methods.add(d)
        elif op == "W":
            d, scheme = args
            if d in self.defs:
                self.schemes[scheme] = d
        elif op in ("R", "r"):
            self.depth += 1 if op == "R" else -1
        elif op in ("L", "E"):
            d, t = args
            if d in self.defs and t in self.defs:
                self.edges[d].add(t)
                if op == "L":
                    self.lex[d].add(t)
        elif op == "C":
            self.stack.append(self.owner)
            members = [d for d in args if d in self.defs]
            if members:
                first = members[0]
                for d in members:
                    self.edges[first].add(d)
                    self.edges[d].add(first)
                if self.owner is None:
                    self.owner = first
                    self.work[first]["attempts"] += 1
                else:
                    self.edges[self.owner].add(first)
        elif op == "c":
            self.owner = self.stack.pop()
        elif op == "P":
            self.work[self.owner]["ports"] += 1
        elif op == "H":
            self.work[self.owner]["checks"] += 1
        elif op in ("G", "A", "I", "V"):
            d = args[0]
            if op == "V":
                d = self.slots.get(d)
            elif op == "I":
                d = self.schemes.get(d)
            if d not in self.defs:
                return
            if self.owner is not None:
                self.edges[self.owner].add(d)
            elif self.depth:
                self.roots.add(d)
            elif op in ("I", "A"):
                self.rest.add(d)
        else:
            raise ValueError((op, args))

    def report(self, case, phase):
        assert not self.stack and not self.depth
        # Methods are never implicit in lexical coverage. Test a policy
        # retaining every open method, independent of call-site inference.
        out = dict(input=case, phase=phase, methods=len(self.methods), roots=len(self.roots),
                   root_methods=len(self.roots & self.methods))
        direct = closure(self.roots, self.lex)
        seen = closure(self.roots, self.edges)
        out["seen_methods"] = len(seen & self.methods)
        methods = closure(self.roots | self.methods, self.edges)
        wide = closure(self.roots | self.methods | self.rest, self.edges)
        assert direct <= seen <= methods <= wide <= self.defs
        for name, ids in [("total", self.defs), ("lex", direct), ("seen", seen),
                          ("all_methods", methods), ("wide", wide), ("far", self.defs - wide)]:
            out[name + "_defs"] = len(ids)
            for key in ("attempts", "checks", "ports"):
                out[name + "_" + key] = sum(self.work[i][key] for i in ids)
        for key in ("checks", "ports"):
            out["outside_" + key] = self.work[None][key]
            out["all_" + key] = out["outside_" + key] + out["total_" + key]
        return out


def read(events, mode):
    current = None
    for line in events:
        op, *args = line.split()
        if op == "X":
            assert current is None
            case, phase, current = args[0], mode, Graph()
        elif op in ("Z", "CALL"):
            if phase != "later" or current.defs or current.work or current.depth:
                yield current.report(case, phase)
            if op == "CALL":
                assert phase == "run"
                phase, current = "later", Graph()
            else:
                assert phase != "run"
                current = None
        elif current is not None:
            current.step(op, *args)
    assert current is None


def main(out, mode):
    with gzip.open(out / f"{mode}.events.gz", "rt") as f:
        records = list(read(f, mode))
    assert sum(r["phase"] == mode for r in records) == 43
    with (out / f"{mode}.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=records[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(records)
    for phase in (mode, "later"):
        rows = [r for r in records if r["phase"] == phase]
        if rows:
            print(phase, len(rows), {k: sum(r[k] for r in rows)
                 for k in records[0] if k not in ("phase", "input")})


if __name__ == "__main__":
    for m in ("check", "run"):
        main(Path(sys.argv[1]), m)
