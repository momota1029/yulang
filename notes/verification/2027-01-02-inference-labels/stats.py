"""Recompute totals from the archived observations, without a toolchain build."""

import csv
import sys
from collections import Counter
from pathlib import Path
from statistics import median

p = Path(sys.argv[1])


def read(name):
    with (p / f"{name}.csv").open() as f:
        return list(csv.DictReader(f))


def total(rows, field):
    return sum(int(r[field]) for r in rows)


def cost(rows):
    return [total(rows, k + "_ns") for k in ("gate", "build", "save")]


def describe(rows, fields):
    return sorted(Counter(tuple(r[k] for k in fields) for r in rows).items())


def study():
    census = read("census")
    plans = read("plans")
    inline = read("inline")
    for phase in ("1", "2"):
        for action in ("make-inline", "inline"):
            subset = [
                r for r in inline if r["phase"] == phase and r["action"] == action
            ]
            print(
                phase,
                action,
                "calls",
                total(subset, "calls"),
                "files with any flow",
                sorted({r["file"] for r in subset if int(r["flows"])}),
                "calls with any flow",
                total([r for r in subset if int(r["flows"])], "calls"),
            )
        count = [r for r in census if r["phase"] == phase]
        rows = [r for r in plans if r["phase"] == phase]
        ready = [r for r in rows if r["prediction"] == "ready"]
        assert len(ready) == sum(
            int(r["visits"]) for r in count if r["prediction"] == "ready"
        )
        print(
            "pass",
            phase,
            "calls",
            total(count, "visits"),
            "bodies",
            total(count, "bodies"),
            "self ns",
            total(count, "body_self_ns"),
        )
        print("gate, build, save ns", cost(count), "on selected functions", cost(rows))
        print("entry ok", total([r for r in count if r["entry"] == "ok"], "visits"))
        print(
            "plans",
            describe(
                rows,
                [
                    "file",
                    "name",
                    "status",
                    "context",
                    "prediction",
                    "verdict",
                    "detail",
                ],
            ),
        )
        print(
            "ready",
            describe(
                ready,
                ["name", "diff", "reads", "source_reads", "first", "transit", "trace"],
            ),
        )
        # Each prediction was generated from an earlier completed body.
        # The same source can be used again only after the real check ran.
        last = {}
        for r in ready:
            i = int(r["i"])
            assert last.get(r["file"], 0) <= i
            last[r["file"]] = i + int(r["size"])
        for condition, options in [
            ("unary", "13"),
            ("earlier label", "23"),
            ("both", "3"),
        ]:
            candidates = [r for r in count if r["filter"] in options]
            active = {(r["file"], r["i"]) for r in rows if r["filter"] in options}
            kept = [
                r
                for r in ready
                if r["filter"] in options and (r["file"], r["prev"]) in active
            ]
            print(
                condition,
                "attempts",
                total(candidates, "visits"),
                "observer ns",
                cost(candidates),
                "retained",
                len(kept),
                total(kept, "work"),
                "body ns",
                total(kept, "body_ns"),
            )
        for key, hits in [
            ("same identity", [r for r in ready if r["context"] == "exact"]),
            (
                "same components",
                [
                    r
                    for r in ready
                    if r["context"] in ("exact", "visibility") and r["diff"] == "0"
                ],
            ),
            (
                "no observed use",
                [
                    r
                    for r in ready
                    if r["context"] in ("exact", "visibility")
                    and r["source_reads"] == "0"
                ],
            ),
        ]:
            # A hit would not produce a fresh observation. Discard its source
            # and charge the next miss to normal compilation.
            omitted = set()
            selected = []
            for r in hits:
                if (r["file"], r["prev"]) in omitted:
                    continue
                omitted.add((r["file"], r["i"]))
                selected.append(r)
            print(
                key,
                "all",
                len(hits),
                total(hits, "work"),
                "without refresh",
                len(selected),
                total(selected, "work"),
                "body ns",
                total(selected, "body_ns"),
                "build ns",
                total(selected, "build_ns"),
            )
        for name in sorted({r["name"] for r in ready}) + ["all"]:
            selected = [r for r in ready if name in ("all", r["name"])]
            print(
                name,
                "predictions",
                len(selected),
                "covered",
                total(selected, "work"),
                "body ns",
                total(selected, "body_ns"),
                "observer ns",
                cost(selected),
            )
    controls = read("controls")
    print(
        "controls",
        describe(
            [r for r in controls if int(r["prev"])],
            ["file", "name", "context", "prediction", "verdict", "reads"],
        ),
    )
    for file in ("control", "unhandled", "exit", "alias", "cut", "wrong"):
        print(
            file,
            describe([r for r in controls if r["file"] == file], ["label", "status"]),
        )


def speed(name):
    print(name)
    timing = read(name)
    for k in ("cpu", "wall"):
        values = []
        for sample in ("1", "2", "3"):
            rows = [r for r in timing if r["sample"] == sample]
            assert len(rows) == 43
            a, b = [total(rows, name + "_" + k + "_ns") for name in ("base", "fixed")]
            diff = 100 * (b / a - 1)
            print(k, sample, a, b, f"{diff:+.3f}%")
            values.append(diff)
        print(
            k,
            "median (min, max)",
            f"{median(values):+.3f}% ({min(values):+.3f}%, {max(values):+.3f}%)",
        )


def folds():
    before = (p / "base.wide").read_text().splitlines()
    after = (p / "fixed.wide").read_text().splitlines()
    assert len(before) == len(after) == 24
    expected = {"empty": "(true, 0, true)", "outer": "(2, 7, 2, 8)"}
    for key, value in (("true", "true"), ("s", r"\"s\""), ("0.5", "0.5")):
        expected[key + "-once"] = value
        expected[key + "-twice"] = f"({value}, {value})"
    for name, v in sorted(expected.items()):
        a, b = (
            [l for l in lines if l.startswith(name + ".yu ")]
            for lines in [before, after]
        )
        assert len(a) == len(b) == 3
        if name.endswith("-once"):
            assert a == b
        else:
            assert all("InconsistentTypes" in l for l in a)
        assert b[0].endswith("check Ok(([], [])) Ok([])")
        assert all(f'Ok(["{v}"])' in l for l in b[1:])
        assert b[2].endswith("[] Ok([])")
    print("fold cases", len(expected))


study()
if (p / "busy.csv").exists():
    speed("busy")
speed("timing")
folds()
