#!/usr/bin/env python3
"""Check every named bluster entry in the guide, including S4-only operations."""

import argparse
from collections import Counter
from pathlib import Path
import re

from check_exports import exports
from check_guide import GUIDE, STD

# Names used for dispatch, accessing or printing an R parameter, and
# private-looking exports for extending parameter classes.
R_ONLY = {"clusterRows", "centers", "centers<-", "show", "updateObject",
          ".defaultScalarArguments", ".extractScalarArguments", ".showScalarArguments"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--source", type=Path, help="bluster source tar.gz instead of installed R")
    args = parser.parse_args()
    version, expected = exports(args.rscript, "bluster", r"^[A-Za-z]|^\.[a-z]", args.source)
    text = (GUIDE / "bluster.md").read_text(encoding="utf-8")
    rows = re.findall(r"^\| `([.\w<-]+)` \| (.*?) \|", text, re.MULTILINE)
    observed = Counter(key for key, _ in rows)
    if observed != expected or not observed:
        raise AssertionError(f"missing {expected - observed}, extra {observed - expected}")
    available = {f"std::{path.parent.name}::{path.stem}::{name}"
                 for folder in ["bioc", "stats"] for path in (STD / folder).glob("*.yu")
                 for name in re.findall(r"^pub (?!struct |role )(\w+)", path.read_text(), re.M)}
    compared = 0
    for name, operation in rows:
        if name in R_ONLY:
            if operation != "—":
                raise AssertionError(f"{name} belongs to R object dispatch and access")
        else:
            target = re.fullmatch(r"`([:\w]+)`", operation)
            if not target or target[1] not in available:
                raise AssertionError(f"{name}: missing Yulang function {operation}")
            compared += 1
    print(f"bluster {version}: {len(observed)} named exports, {compared} calculations, "
          f"{len(observed) - compared} R object operations")


if __name__ == "__main__":
    main()
