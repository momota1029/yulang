"""Run with tools/census/inference_time/runtime.rs linked to the candidate."""
import csv
import json
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
VARIANTS = ("typed", "infer", "algebra")


def program(variant, leaves, public):
    lines = [(HERE / (variant + ".yu.in")).read_text().rstrip()]
    algebra = variant == "algebra"
    binding = "our" if public else "my"
    lines.append(binding + (" doc alg =" if algebra else " doc () ="))

    def node(first, size):
        if size == 1:
            rhs = f'alg.text "{first}"' if algebra else f'leaf {{v:"{first}"}}'
        else:
            half = size // 2
            left, right = node(first, half), node(first + half, half)
            rhs = (f"alg.join {left} {right}" if algebra
                   else f"group {{left:{left},right:{right}}}")
        name = f"n{len(lines) - 2}"
        lines.append(f"    my {name} = {rhs}")
        return name

    result = node(0, leaves)
    lines.append("    " + result)
    if algebra:
        lines.append("(doc html, doc md)")
    else:
        lines.extend(["my tree = doc()",
                      "(tree.render (html {tag:0}), tree.render (md {tag:1}))"])
    return "\n".join(lines) + "\n"


def measure(runner, directory, public, out):
    for leaves in (2, 4, 8, 16, 32, 64, 128):
        html = "".join(f"<p>{i}</p>" for i in range(leaves))
        md = "".join(map(str, range(leaves)))
        samples = {v: [] for v in VARIANTS}
        types = {}
        for i in range(10):
            offset = i % len(VARIANTS)
            for v in VARIANTS[offset:] + VARIANTS[:offset]:
                path = directory / (v + ".yu")
                path.write_text(program(v, leaves, public))
                row = json.loads(subprocess.check_output([runner, path, "native"], timeout=15))
                assert row["status"] == "ok" and not row["stdout"], (v, leaves, row)
                assert row["roots"] == [f'("{html}", "{md}")'], (v, leaves, row["roots"])
                if public:
                    [[name, ty]] = row["types"]
                    assert name == "doc" and ty and "…" not in ty, (v, leaves, ty)
                else:
                    assert not row["types"], row["types"]
                    ty = ""
                assert types.setdefault(v, ty) == ty
                if i:
                    samples[v].append((sum(row["stats"]["ns"]), row["run_ns"]))
        assert types["typed"] == types["infer"]
        for v in VARIANTS:
            out.writerow(["our" if public else "my", leaves, v, (directory / (v + ".yu")).stat().st_size,
                          len(types[v]), *map(statistics.median, zip(*samples[v]))])
        sys.stdout.flush()


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["binding", "leaves", "variant", "bytes", "type_chars", "inspect_ns", "run_ns"])
    with tempfile.TemporaryDirectory() as tmp:
        for export in (False, True):
            measure(sys.argv[1], Path(tmp), export, writer)
