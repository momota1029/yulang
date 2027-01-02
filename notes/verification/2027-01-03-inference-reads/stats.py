"""Conservative coverage, parent intervals counted once, and paired timings."""

import csv
import sys
from collections import Counter
from pathlib import Path
from statistics import median

p = Path(sys.argv[1])


def rows(name):
    with (p / f"{name}.csv").open() as f:
        return list(csv.DictReader(f))


def group(rs, *keys):
    return sorted(Counter(tuple(x[k] for k in keys) for x in rs).items())


def total(rs, k):
    return sum(int(x[k]) for x in rs)


def timing(name):
    data = rows(name)
    assert len(data) == 172
    fits = [r for r in data if r["index"] == "4" and r["sample"] != "0"]
    assert len(fits) == 3 and all(r["name"] == "22_variable_fit.yu" for r in fits)
    print(
        name,
        "fit cpu changes",
        [
            f"{100 * (int(x['fixed_cpu_ns']) / int(x['base_cpu_ns']) - 1):+.3f}%"
            for x in fits
        ],
    )
    for clock in ("cpu", "wall"):
        differences = []
        for i in ("1", "2", "3"):
            r = [x for x in data if x["sample"] == i]
            assert len(r) == 43
            a, b = [
                total(r, build + "_" + clock + "_ns") for build in ("base", "fixed")
            ]
            delta = 100 * (b / a - 1)
            differences.append(delta)
            print(name, clock, i, a, b, f"{delta:+.3f}%")
        print(
            name,
            clock,
            "median and range",
            f"{median(differences):+.3f}% [{min(differences):+.3f}%, {max(differences):+.3f}%]",
        )


def stats():
    applied = rows("applied")
    assert len(applied) == 172
    for phase in (1, 2):

        def run(name, phase=phase):
            return [r for r in rows(name) if int(r["phase"]) == phase]

        all_calls = run("census")
        programs = [
            r for r in applied if int(r["pass"]) == phase - 1 and r["public"] == "false"
        ]
        assert len(programs) == 43
        eligible = [r for r in all_calls if r["comparison"] != "none"]
        hits = [r for r in run("predictions") if r["comparison"] not in ("", "miss")]
        print(
            "pass",
            phase,
            "total",
            total(all_calls, "calls"),
            "candidates",
            total(eligible, "calls"),
            "entry/end ns",
            total(eligible, "entry_ns"),
            total(eligible, "end_ns"),
        )
        print(
            "frozen",
            group(hits, "name", "comparison"),
            "bodies",
            total(hits, "work"),
            "ns",
            total(hits, "body_ns"),
        )
        print(
            "prior ready",
            group(
                [r for r in run("predictions") if r["old_prediction"] == "ready"],
                "name",
                "outcome",
                "comparison",
                "escapes",
            ),
        )
        print(
            "applied",
            [
                (k, total(programs, k))
                for k in ["visits", "attempts", "stores", "skips"]
            ],
        )
        print("changed", [(r["file"], r["skips"]) for r in programs if int(r["skips"])])
        print(
            "visits saved",
            total(all_calls, "calls") - total(programs, "visits"),
            "predicted descendants",
            total(hits, "size") - len(hits),
        )
        reuse = [r for r in eligible if r["route"] in ("reuse", "dag")]
        print(
            "already handled",
            total(reuse, "calls"),
            "entry/end ns",
            total(reuse, "entry_ns"),
            total(reuse, "end_ns"),
        )
        mapping = run("mapping")
        assert total(mapping, "bodies") == 11311
        recovered = [
            r for r in mapping if r["named"] == "anchor" and r["scratch"] == "match"
        ]
        print(
            "anchor failures",
            total([r for r in mapping if r["named"] == "anchor"], "bodies"),
            "recovered",
            total(recovered, "bodies"),
            "self ns",
            total(recovered, "self_ns"),
        )
        for name in ("numbers", "check_label", "select_row", "incomplete"):
            chosen = [
                r for r in run("scratch") if r["file"] == "4" and r["name"] == name
            ]
            print(name, group(chosen, "named", "s_status", "s_owners", "s_writes"))
            print("observations", group(chosen, "label", "side", "first", "change"))
            matched = [r for r in chosen if r["s_status"] == "match"]
            assert sum(int(r["size"]) for r in chosen) == len(
                {
                    x
                    for r in chosen
                    for x in range(int(r["i"]), int(r["i"]) + int(r["size"]))
                }
            )
            print(
                "matched",
                len(matched),
                "work",
                total(matched, "work"),
                "ns",
                total(matched, "body_ns"),
            )
    controls = rows("controls")
    print(
        "control predictions",
        group([r for r in controls if r["comparison"] != "miss"], "file", "comparison"),
    )
    print(
        "observed operations",
        group([r for r in controls if int(r["uses"])], "file", "outcome"),
    )
    for name in ("early", "base"):
        if (p / f"{name}.csv").exists():
            timing(name)


stats()


def additional():
    for name in ("v1-mapping", "early-mapping", "mapping"):
        observations = rows(name)
        for phase in ["1", "2"]:
            selected = [r for r in observations if r["phase"] == phase]
            assert total(selected, "bodies") == 11311
            changes = Counter()
            for r in selected:
                changes[r["named"] == "match", r["scratch"] == "match"] += int(
                    r["bodies"]
                )
            print(
                name,
                phase,
                "stable, gained, lost",
                changes[True, True],
                changes[False, True],
                changes[True, False],
            )
    for prefix in ("v1-", "early-", ""):
        tested = [x for x in rows(prefix + "controls") if x["comparison"] != "miss"]
        print(prefix + "controls", group(tested, "comparison"))
    hits = [
        x
        for x in rows("predictions")
        if x["comparison"] == "match" and x["phase"] == "2"
    ]
    for phase in ("1", "2"):
        rs = [r for r in rows("predictions") if r["phase"] == phase]
        chosen = [r for r in rs if r["comparison"] != "miss"]
        assert all(
            r["comparison"] == "match" and r["escapes"] == r["uses"] == "0"
            for r in chosen
        )
        assert {(r["file"], r["i"]) for r in chosen} == {
            (r["file"], r["i"]) for r in rs if r["old_prediction"] == "ready"
        }
        for types in ("true", "false"):
            results = [
                x
                for x in rows("applied")
                if x["pass"] == str(int(phase) - 1) and x["public"] == types
            ]
            assert len(results) == 43
            assert total(results, "skips") == len(chosen)
            assert total(results, "stores") == len(rs) - len(chosen)
            assert (
                total(results, "visits") + total(chosen, "size") - len(chosen) == 17499
            )
    print("observed paths", group(hits, "name", "actions", "uses", "escapes"))
    for name in sorted({r["name"] for r in hits}):
        counts = Counter(r["plan"] for r in hits if r["name"] == name)
        print(name, "distinct sources", len(counts), "most uses", max(counts.values()))
    counts = rows("attribution")
    assert total(counts, "bodies") == 11311
    for stage in ("named", "before", "status"):
        matched = [r for r in counts if r[stage] == "match"]
        print(stage, "matches", total(matched, "bodies"))
    for field in ("named", "before"):
        changes = Counter()
        for r in counts:
            changes[r[field], r["status"], r["alias"], r["consensus"]] += int(
                r["bodies"]
            )
        print(
            field,
            "changed",
            sorted(
                (k, n)
                for k, n in changes.items()
                if (k[0] == "match") != (k[1] == "match")
            ),
        )
    for name in (
        "numbers",
        "check_label",
        "select_row",
        "incomplete",
        "parse",
        "for_in",
    ):
        all_calls = [r for r in rows("hot") if r["name"] == name]
        matched = [r for r in all_calls if r["status"] == "match"]
        print(
            name,
            total(all_calls, "bodies"),
            "matches",
            total(matched, "bodies"),
            "self ns",
            total(matched, "self_ns"),
            "closure count changed",
            total([r for r in matched if r["change"] == "1"], "bodies"),
        )
    cases = rows("occurrences")
    print(
        "all overlapping slots",
        group(
            [r for r in cases if r["before"] == "overlap"],
            "overlap",
            "disagree",
            "split",
            "merge",
            "status",
        ),
    )
    print(
        "overlap recovered",
        group(
            [x for x in cases if x["before"] == "overlap" and x["status"] == "match"],
            "name",
            "disagree",
            "split",
            "merge",
        ),
    )


if (p / "attribution.csv").exists():
    additional()
