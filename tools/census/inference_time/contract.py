"""Use the declared provider for each entry and its stripped copy."""
import subprocess
import tomllib
from pathlib import Path


# Source files, run contracts and provider choices must use the same Y2 tree.
Y2_REVISION = "a58eefc31e22141574b6f20c6a5748151c6d79f1"


def hosts(revision=Y2_REVISION):
    root = Path(__file__).resolve().parents[3]
    manifest = subprocess.check_output(
        ["git", "show", f"{revision}:tests/yulang/cases.toml"], cwd=root, text=True)
    result = {}
    for row in tomllib.loads(manifest)["case"]:
        if "file" not in row or "host" not in row:
            continue
        directory, name = row["file"].rsplit("/", 1)
        for prefix in ("main", "stripped", "migrated"):
            result[f"{prefix}__tests_yulang_{directory.replace('/', '_')}/{name}"] = row["host"]
    return result
