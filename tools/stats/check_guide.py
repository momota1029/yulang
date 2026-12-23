"""Run the examples in the statistics guide with only the CLI and Python."""

import argparse
import re
import subprocess
from pathlib import Path

GUIDE = Path("examples/stats/README.md")
ROOT = Path("lib/std/stats.yu")


def verify(binary, write_yu=None):
    guide = "\n".join(p.read_text(encoding="utf-8") for p in sorted(GUIDE.parent.glob("*.md")))
    sources = [ROOT, *sorted(ROOT.with_suffix("").glob("*.yu"))]
    names = []
    types = []
    for source in sources:
        declarations = re.findall(
            r"^pub (?!use )(?:(role|struct) )?(\w+)",
            source.read_text(encoding="utf-8"),
            re.MULTILINE,
        )
        for kind, name in declarations:
            (types if kind else names).append(name)
    missing = [name for name in names + types if not re.search(rf"\b{name}\b", guide)]
    if missing or not names or len(names) != len(set(names)) or len(types) != len(set(types)):
        raise AssertionError(f"check duplicated or missing public names: {missing}")
    modules = list(
        dict.fromkeys(re.findall(r"^#{2,3} .*?(std::stats(?:::\w+)*)", guide, re.MULTILINE))
    )
    imports = "".join(f"use {module}::*\n" for module in modules)
    bindings = "".join(f"my exported_{name} = {name}\n" for name in names)
    probe = "say: exported_mean [2,3,4]\nsay: exported_median [1,2,7]\n"
    public_api = imports + bindings + probe
    if write_yu is not None:
        write_yu.mkdir(parents=True, exist_ok=True)
        (write_yu / "stats_public_api.yu").write_text(public_api, encoding="utf-8")
    result = subprocess.run(
        [binary, "run"],
        input=public_api,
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
        if write_yu is not None:
            (write_yu / f"stats_guide_{index:03}.yu").write_text(snippet, encoding="utf-8")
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
    print(
        f"{len(names)} public values and {len(types)} types/roles from {len(modules)} modules, {len(snippets)} examples passed"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--write-yu", type=Path, help="save inputs for Wasm or JIT replay")
    args = parser.parse_args()
    verify(args.binary.resolve(), args.write_yu)
