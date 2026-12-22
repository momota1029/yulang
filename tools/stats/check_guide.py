"""Run the examples in the statistics guide with only the CLI and Python."""

import argparse
import re
import subprocess
from pathlib import Path

GUIDE = Path("examples/stats/README.md")
ROOT = Path("lib/std/stats.yu")


def verify(binary):
    guide = GUIDE.read_text(encoding="utf-8")
    sources = [ROOT, *sorted(ROOT.with_suffix("").glob("*.yu"))]
    names = []
    for source in sources:
        names.extend(
            re.findall(r"^pub (?!use )(\w+)", source.read_text(encoding="utf-8"), re.MULTILINE)
        )
    missing = [name for name in names if not re.search(rf"\b{name}\b", guide)]
    if missing or not names or len(names) != len(set(names)):
        raise AssertionError(f"check duplicated or missing public names: {missing}")
    modules = list(
        dict.fromkeys(re.findall(r"^#{2,3} .*?(std::stats(?:::\w+)*)", guide, re.MULTILINE))
    )
    imports = "".join(f"use {module}::*\n" for module in modules)
    bindings = "".join(f"my exported_{name} = {name}\n" for name in names)
    probe = "say: exported_mean [2,3,4]\nsay: exported_median [1,2,7]\n"
    result = subprocess.run(
        [binary, "run"],
        input=imports + bindings + probe,
        text=True,
        stdout=subprocess.PIPE,
        check=True,
        timeout=60,
    )
    if result.stdout.splitlines() != ["3.0", "2.0"]:
        raise AssertionError(result.stdout)
    snippets = re.findall(r"```yulang\n(.*?)```", guide, re.DOTALL)
    if not snippets:
        raise AssertionError("no Yulang examples")
    for index, snippet in enumerate(snippets, 1):
        result = subprocess.run(
            [binary, "run"],
            input=snippet,
            check=False,
            text=True,
            stdout=subprocess.PIPE,
            timeout=60,
        )
        if result.returncode or not result.stdout:
            raise AssertionError(f"guide example {index}\n{snippet}")
    print(f"{len(names)} public names from {len(modules)} modules, {len(snippets)} examples passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    verify(parser.parse_args().binary.resolve())
