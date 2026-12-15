"""Run one increasing series per invocation, keeping partial results on failure."""
import argparse
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
previous = runpy.run_path(str(HERE.parents[1] / "obs/yumark/measure.py"))
SIZES = [2 ** p for p in range(7, 16)]


def chain(variant, leaves):
    # Same source order, values and node count. Every join extends the prefix.
    program = generate(variant, 2)
    header, rest = program.split("    my n0 = ", 1)
    _, tail = rest.split("    n2\n", 1)
    lines = []
    for i in range(leaves):
        value = f'leaf {{v:"{i}"}}' if variant == "infer" else f'alg.text "{i}"'
        right = f"n{len(lines)}"
        lines.append(f"    my {right} = {value}")
        if i:
            value = (f"group {{left:{left},right:{right}}}" if variant == "infer"
                     else f"alg.join {left} {right}")
            lines.append(f"    my n{len(lines)} = {value}")
        left = f"n{len(lines) - 1}"
    return header + "\n".join(lines) + f"\n    {left}\n" + tail


def generate(variant, leaves):
    if variant.startswith("chain-"):
        return chain(variant.removeprefix("chain-"), leaves)
    if variant == "entry":
        program = previous["program"]("algebra", leaves, True)
        end = "(doc html, doc md)\n"
        assert program.endswith(end)
        return program.removesuffix(end) + (HERE / "entry.yu.in").read_text()
    return previous["program"](variant, leaves, True)


def series(binary, work, variant):
    # Run the final size in isolation with additional headroom when
    # the series hit its memory limit during that warmup.
    final = variant == "infer-last"
    folder = work / variant
    folder.mkdir(parents=True, exist_ok=True)
    files = []
    sizes = [2 ** p for p in range(3, 14)] if variant.startswith("chain-") else SIZES
    if final:
        sizes = [SIZES[-1]]
    for leaves in sizes:
        path = folder / f"{leaves}.yu"
        path.write_text(generate("infer" if final else variant, leaves))
        files.append(path)
    with (work / f"{variant}.jsonl").open("w") as out:
        limits = ["1835008", "16"] if final else ["1048576", "8"]
        subprocess.run([binary, *limits, *files], stdout=out, check=True, timeout=90)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("variant", choices=("infer", "infer-last", "algebra", "entry",
                                            "chain-infer", "chain-entry"))
    args = parser.parse_args()
    series(args.work / "bench", args.work, args.variant)
