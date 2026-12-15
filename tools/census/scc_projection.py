"""Check production graphs from fixed inputs and mutually recursive declarations."""
import argparse
from collections import Counter
import csv
from pathlib import Path
import json
import subprocess

from inference_time.measure import cases

ROOT = Path(__file__).resolve().parents[2]


def groups():
    # Cyclic dependencies of different arities. Also reverse the declarations
    # without changing the call graph or the independent formal parameters.
    for width in (2, 3, 5, 8, 16):
        for kind, params, base, args in (
            ("identity", "x", "x", "x"),
            ("tuple", "x", "(x, x)", "x"),
            ("callback", "f x", "f x", "f x"),
            ("thunk", "f x", "f()", "f x"),
            ("return", "f g", "f", "g f"),
            ("computed", "(x: [_] bool)", "x", "x"),
        ):
            definitions = [
                f"our loop{i} {params} = if true: {base} else: loop{(i+1) % width} {args}"
                for i in range(width)
            ]
            for order in ("forward", "reverse"):
                if order == "reverse":
                    definitions.reverse()
                yield f"{kind}-{width}-{order}.yu", "\n".join(definitions) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path)
    parser.add_argument("fixed", type=Path, help="current check_types_census directory")
    parser.add_argument("out", type=Path)
    opts = parser.parse_args()
    out = opts.out.resolve()
    generated = out / "generated"
    generated.mkdir(parents=True, exist_ok=True)
    expected = cases(opts.fixed)
    if len(expected) != 610:
        raise ValueError("expected the 610 fixed cases")
    paths = {(opts.fixed / "corpus" / file).resolve(): file for file in expected}
    for file, text in groups():
        path = generated / file
        path.write_text(text)
        paths[path] = f"generated/{file}"
    run = subprocess.run([opts.probe], text=True, capture_output=True, check=True,
                         input="".join(f"{p}\n" for p in paths), timeout=90)
    for file, result in zip(paths.values(), run.stdout.splitlines(), strict=True):
        response, _ = json.loads(result)
        if file in expected:
            record = expected[file]
            if record["status"] in ("ok", "ok_ellipsis"):
                if response.get("Ok") != record["out"]:
                    raise ValueError((file, response))
            elif "Err" not in response or not record["err"].endswith(":" + response["Err"]):
                raise ValueError((file, response))
        elif not response.get("Ok") or "…" in response["Ok"]:
            raise ValueError((file, response))

    counts = Counter()
    traces = []
    rows = []
    files = []
    for line in run.stderr.splitlines():
        if line.startswith("FILE "):
            file = paths[Path(line[5:])]
            files.append(file)
            continue
        prefix, kind, body = line.split(" ", 2)
        if prefix != "SCC" or kind not in ("value", "row"):
            raise ValueError(line)
        before, active, roots, after = json.loads(body)
        counts[file, kind] += 1
        rows.append([file, kind, counts[file, kind], len(roots), sum(active),
                     len(set(roots)), sum(map(len, before)), sum(map(len, after))])
        traces.append(body)
    if files != list(paths.values()):
        raise ValueError("trace/file misalignment")
    for file, _ in groups():
        if not counts[f"generated/{file}", "value"]:
            raise ValueError(f"missing contraction in {file}")
    if not any(r[1] == "row" and r[4] > 1 and r[3] > r[5] for r in rows):
        raise ValueError("no row cycle with multiple seeds")

    # Omit a path, add a spurious path, identify two independent inputs,
    # and report an out-of-bounds representative.
    negative = [
        "[[[],[0]],[true,false],[0,1],[[],[]]]",
        "[[[],[]],[true,false],[0,1],[[],[0]]]",
        "[[[],[]],[true,true],[0,0],[[],[]]]",
        "[[[]],[false],[1],[[]]]",
    ]
    verdicts = subprocess.check_output(
        ["lean", "--trust=0", "-DwarningAsError=true", "--run", "../tools/census/SccProjection.lean"],
        cwd=ROOT / "lean", text=True, input="\n".join(traces + negative) + "\n", timeout=90,
    ).splitlines()
    for i, (want, got) in enumerate(zip(["accept"] * len(rows) + ["reject"] * len(negative),
                                        verdicts, strict=True)):
        if want != got:
            raise ValueError((i, rows[i] if i < len(rows) else "control", got))
    (out / "graphs.jsonl").write_text("\n".join(traces) + "\n")
    with (out / "projection.csv").open("w") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow("file kind index vertices seeds representatives edges_before edges_after".split())
        writer.writerows(rows)
    print(f"{len(rows)} graphs matched, {len(negative)} corruptions rejected")


if __name__ == "__main__":
    main()
