"""Cross-check the shadow and both physical implementations over the same inputs."""
from pathlib import Path
import csv

root = Path(__file__).resolve().parent


def read_table(name):
    with (root / f"{name}.csv").open() as f:
        return list(csv.DictReader(f))


def for_run(name, run):
    return [r for r in read_table(name) if int(r["pass"]) == run]


for run in (1, 2):
    counts = for_run("counts", run)
    assert len(counts) == 59 and counts[-1]["case"] == "corpus"
    groups = [counts[-1], *counts[43:-1]]
    for version in ("fields", "all"):
        actual = for_run(version, run)
        assert [r["case"] for r in actual] == ["corpus", *map(str, range(43, 58))]
        for predicted, observed in zip(groups, actual, strict=True):
            logical = int(predicted["new"]) + int(predicted["cloned"])
            saved = int(predicted["saved_columns"])
            if version == "all":
                saved += int(predicted["saved_other_scalar"]) + int(predicted["saved_empty"])
            assert logical == int(observed["logical"])
            assert logical - saved == int(observed["physical"])
            assert 24 * logical == int(observed["eager_bytes"])
            assert 24 * (logical - saved) + 8 * int(observed["offsets"]) == int(observed["payload_bytes"])
    copies = for_run("copies", run)[0]
    masks = {r["measure"]: r for r in for_run("masks", run) if r["group"] == "corpus"}
    for kind, key in [("copies", "copies"), ("ports", "logical"), ("ports_by_copy", "logical")]:
        assert sum(map(int, list(masks[kind].values())[3:])) == int(copies[key])
    assert int(masks["ports"]["none"]) >= int(copies["untouched_1"])
