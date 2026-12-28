"""Extract entry edges from Callgrind Ir files and pair them with allocation counts."""
from collections import Counter
from hashlib import sha256
import csv
import json
from pathlib import Path
import re
import sys


def counts(path):
    raw = path.read_text()
    assert re.search(r'^events: Ir$', raw, re.M)
    symbols = dict(re.findall(r'^c?fn=\((\d+)\) (.+)', raw, re.M))
    totals = Counter()
    caller = callee = ""
    lines = iter(raw.splitlines())
    for line in lines:
        if line.startswith("fn=("):
            caller = symbols[line[4:].split(")")[0]]
        elif line.startswith("cfn=("):
            callee = symbols[line[5:].split(")")[0]]
        elif line.startswith("calls="):
            cost = int(next(lines).split()[1])
            if caller.endswith(("math_pdf::layout", "count::main")) and "Prelude>::compile_with_math_literals::<" in callee:
                key = "compile"
            elif "Prelude>::compile_with_math_literals::<" in caller and callee.endswith("Prelude>::link_script"):
                key = "link"
            elif caller.endswith("Prelude>::compile_linked") and callee.endswith("Prelude>::compile_body"):
                key = "body"
            elif caller.endswith("math_pdf::layout") and "Script>::execute" in callee:
                key = "execute"
            elif caller.endswith("Prelude>::compile_body") and callee.endswith("Preparation>::link"):
                key = "finish"
            elif caller.endswith("Prelude>::compile_body") and callee.endswith("Program>::prepare_script"):
                key = "prepare"
            elif callee.endswith("modules::At>::lookup"):
                key = "lookup"
            elif callee.endswith("text::Modules>::local"):
                key = "member"
            elif callee.endswith("flow::Env>::get"):
                key = "env"
            else:
                continue
            totals[key + "_ir"] += cost
            totals[key + "_calls"] += int(line[6:].split()[0])
    assert totals["compile_calls"] == totals["body_calls"] == 1, totals
    assert totals["compile_ir"] >= totals["body_ir"] + totals["link_ir"] > 0
    totals["total_ir"] = int(re.search(r"^totals: (\d+)", raw, re.M)[1])
    return totals


def collect(root, task, label):
    out = root / f"{task}-{label}"
    fields, values = out.with_suffix(".alloc").read_text().splitlines()
    row = dict(task=task, version=label, **counts(out.with_suffix(".cg")))
    row.update(zip(fields.split(), map(int, values.split()), strict=True))
    if task in ("paths", "graphics"):
        pdf = out.with_suffix(".pdf").read_bytes()
        assert pdf == out.with_suffix(".cg.pdf").read_bytes()
        for ext in ("pdf", "html", "image"):
            row[ext + "_sha256"] = sha256(out.with_suffix("." + ext).read_bytes()).hexdigest()
    return row


def examples(root):
    with (root / "examples.csv").open("w") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["task", "image_bytes", "image_sha256", "pdf_bytes", "pdf_sha256"])
        sources = sorted((root / "before/examples").glob("yumark_*/main.yu"))
        assert len(sources) == 18
        for src in sources:
            name = src.parent.name.removeprefix("yumark_")
            row = [name]
            for ext in ("image", "pdf" if name == "book" else "debug.pdf"):
                a, b = [(root / f"{name}-{v}.{ext}").read_bytes() for v in ("before", "after")]
                assert a and a == b, (name, ext)
                row.extend((len(a), sha256(a).hexdigest()))
            out.writerow(row)


if __name__ == "__main__":
    directory, *tasks = sys.argv[1:]
    root = Path(directory)
    examples(root)
    for task in tasks:
        for label in ("before", "after"):
            print(json.dumps(collect(root, task, label)))
