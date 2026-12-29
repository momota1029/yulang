"""Compare release paths, including the execution phase of math_pdf."""
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-28-name-lookup"))
from profile import counts


def read(root, name, variant, version):
    out = root / f"{name}-{variant}"
    cg = out.with_suffix(".cg")
    fields, values = out.with_suffix(".alloc").read_text().splitlines()
    row = dict(task=name, version=version, **counts(cg))
    row.update(zip(fields.split(), map(int, values.split()), strict=True))
    if name in ("paths", "graphics"):
        assert row["execute_calls"] == 1
        row["pdf_sha256"] = sha256(out.with_suffix(".cg.pdf").read_bytes()).hexdigest()
    return row


root, candidate, *tasks = sys.argv[1:]
for task in tasks:
    a, b = [read(Path(root), task, v, label)
            for v, label in [("before", "before"), (candidate, "after")]]
    for key in ("control_words", "pdf_sha256"):
        assert a.get(key) == b.get(key)
    print(json.dumps(a))
    print(json.dumps(b))
