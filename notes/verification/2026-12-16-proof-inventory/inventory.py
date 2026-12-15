"""Regenerate the inventory from repository root. See README.md for Reach.lean."""
import argparse
import csv
from collections import Counter
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
SOUND = "Yulang.UnifiedInference.RecursiveExecution.sound"
# A review boundary for this snapshot. Keep it independent of barrel import order.
COMPANIONS = """
CallbackFold CommandRole ConstructorInference EntryColumns ListCases MethodVisibility
NamedComputation OpenListMap ParseInterface RecordObservation RecursiveStream
RoleInputs RuleInference SccProjection ShapeObservations StringOrder TestRoots
""".split()


def tracked(*paths):
    return subprocess.check_output(["git", "ls-files", *paths], text=True).splitlines()


def imports():
    paths = tracked("lean/*.lean", "tools/*.lean")
    names = {p: p.removeprefix("lean/")[:-5].replace("/", ".") for p in paths}
    local = set(names.values())
    result = subprocess.run(
        ["lean", "--trust=0", "--run", str(HERE / "Imports.lean")], cwd="lean",
        input="".join("../" + p + "\n" for p in paths),
        stdout=subprocess.PIPE, text=True, check=True,
    )
    edges = {}
    for line in result.stdout.splitlines():
        path, *targets = line.split("\t")
        for t in targets:
            if t.startswith(("Yulang.", "Fresh.", "Audit.")) and t not in local:
                raise ValueError(f"missing import {t} from {path}")
        edges[names[path.removeprefix("../")]] = [t for t in targets if t in local]
    if len(edges) != len(paths):
        raise ValueError("incomplete import headers")
    return edges


def closure(graph, seeds):
    pending = list(seeds)
    seen = set()
    while pending:
        m = pending.pop()
        if m not in seen:
            seen.add(m)
            pending.extend(graph[m])
    return seen


def declarations(path):
    owners, reached = {}, Counter()
    with path.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            name, module = row["declaration"], row["module"]
            owners[name] = module
            if row["reachable"] == "1":
                reached[module] += 1
    if not reached["Yulang.RecursiveExecution"] or owners.get(SOUND) != "Yulang.RecursiveExecution":
        raise ValueError("expected Reach.lean output for " + SOUND)
    audit = Path("lean/Audit.lean").read_text()
    prints = re.findall(r"^#print axioms (\S+)", audit, re.M)
    return owners, reached, Counter(owners[name] for name in prints)


def references(modules, owners):
    """Conservative text index. Do not interpret namespaces as module prefixes."""
    paths = tracked("spec", "notes", "tools", "scripts", "lean", "rules", ".github",
                    "crates", "apps", "README*.md", "AGENTS.md")
    explicit = re.compile(r"\bYulang/(\w+)\.lean\b")
    token = re.compile(r"\bYulang(?:\.\w+)+")
    short = re.compile(r"(?<![\w./])(\w+)\.lean\b")
    stems = Counter(Path(p).stem for p in paths if p.startswith("lean/") and p.endswith(".lean"))
    for path in paths:
        p = Path(path)
        note = path.startswith("notes/") and p.suffix == ".lean"
        if not note and p.suffix not in {".md", ".rs", ".sh", ".py", ".toml", ".yml", ".txt"}:
            continue
        if p.resolve().is_relative_to(HERE):
            continue
        text = p.read_text()
        found = {"Yulang." + s for s in explicit.findall(text)}
        for name in token.findall(text):
            found.add(owners.get(name, name.removesuffix(".lean")))
        found.update("Yulang." + s for s in short.findall(text) if stems[s] == 1)
        if path.startswith("spec/"):
            for s in re.findall(r"`(\w+(?:\.\w+)*)`", text):
                name = "Yulang." + s
                found.add(owners.get(name, "Yulang." + s.split(".")[0]))
        for m in sorted(found & modules):
            yield m, path


def write(path, fields, rows):
    with path.open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(fields.split())
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("decls", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    out = args.output
    out.mkdir(parents=True, exist_ok=True)
    graph = imports()
    users = {m: set() for m in graph}
    for source, targets in graph.items():
        for t in targets:
            users[t].add(source)
    modules = {m for m in graph if m.startswith("Yulang.")}
    audits = {m for m in graph if m.startswith("Audit.")}
    default = closure(graph, ["Yulang", "Yulang.EOFRoleInference"])
    rec = closure(graph, ["Yulang.RecursiveExecution"])
    core = closure(graph, ["Yulang." + m for m in COMPANIONS])
    fresh = closure(graph, ["Fresh", "Fresh.Audit"])
    examples = closure(graph, ["SpecExamples", "SpecExamplesSettled", "Main"])
    runners = closure(graph, [m for m in graph if m.startswith(("Run", "tools.census."))])
    outside = modules - core - fresh - examples - runners
    affected = closure(users, outside)
    owners, reached, prints = declarations(args.decls)
    counts = Counter(owners.values())
    if not (reached.keys() <= rec <= core and modules <= default
            and modules <= closure(graph, ["Audit"]) and counts.keys() <= graph.keys()):
        raise ValueError("review roots or stale declaration data")
    barrel = Counter(graph["Yulang"])
    refs = sorted(references(modules, owners))
    docs = Counter(m for m, _ in refs)
    sub = {m for m, n in barrel.items() if n > 1}
    print("sources", len(graph), "Yulang", len(modules), "outside", len(outside))
    print("barrel direct/unique/repeated", sum(barrel.values()), len(barrel), len(sub))
    print("second default target only", sorted(modules - closure(graph, ["Yulang"])))
    for key, group in [("sound", reached.keys()), ("recursive", rec), ("core", core),
                       ("fresh", fresh), ("examples", examples), ("runners", runners),
                       ("outside", outside), ("all", modules)]:
        ys = modules & group
        print(key, len(group), len(ys), "decls", sum(counts[m] for m in ys),
              "prints", sum(prints[m] for m in ys), "direct", len(ys & barrel.keys()),
              "referenced", len(ys & docs.keys()))
    print("sound declarations", sum(reached.values()), "loaded", sum(counts.values()))
    print("prints", sum(prints.values()), "audits", len(audits), "affected", len(audits & affected))
    roots = default | fresh | examples | runners | audits | {"Audit", "tools.Reach", "tools.AxiomGate"}
    print("unreached", sorted(set(graph) - closure(graph, roots)))
    for folder in ("spec/", "notes/verification/", "notes/design/", "tools/", ""):
        pairs = [(m, p) for m, p in refs if p.startswith(folder) and m in outside]
        print(folder or "all references", len({m for m, _ in pairs}), len({p for _, p in pairs}))
    write(out / "modules.csv",
          "module outside core recursive fresh examples runners sound decls prints barrel users audits refs",
          ((m, *(int(m in s) for s in (outside, core, rec, fresh, examples, runners)),
            reached[m], counts[m], prints[m], barrel[m], len(users[m] & modules),
            len(users[m] & audits), docs[m]) for m in sorted(modules)))
    write(out / "spec.csv", "module path", ((m, p) for m, p in refs if p.startswith("spec/")))
    write(out / "references.csv", "module path", refs)
    write(out / "imports.csv", "source target",
          ((m, t) for m in sorted(graph) for t in sorted(set(graph[m]))))
    write(out / "audit.csv", "audit affected",
          ((m, int(m in affected)) for m in sorted(audits)))


if __name__ == "__main__":
    main()
