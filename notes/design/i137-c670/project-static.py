import hashlib, json, sys
from pathlib import Path

if len(sys.argv) != 2:
    raise SystemExit("usage: python3 project-static.py FROZEN_C651_CHECKOUT")
root = Path(sys.argv[1])
here = Path(__file__).resolve().parent
meta = json.loads((here / "static-projection.json").read_text())
print("import Lean\n\n/- Projected C651 dependency closure; original namespaces retained. -/\n")
for row in meta["entries"]:
    blob = (root / row["path"]).read_bytes()
    actual = hashlib.sha1(f"blob {len(blob)}\0".encode() + blob).hexdigest()
    assert actual == row["sha"], (row["path"], actual)
    lines = blob.decode().split("\n")
    ns = next(x for x in lines if x.startswith("namespace "))
    if row["path"].endswith("I133Goal650.lean"):
        parent = ns[len("namespace "):].rsplit(".", 1)[0]
        print("namespace " + parent)
        print("/-- Inactive stand-in for the C648 normal route. Nothing about normal answers is checked. -/")
        print("abbrev Pilot648 := Unit")
        print("def runPilot648 (_ : List OriginalFile) (_ : OriginalOccurrence) : Option Pilot648 := none")
        print("end " + parent + "\n")
    print(ns)
    for line in lines[:10]:
        if line.startswith("open "):
            print(line)
    for a,b in row["spans"]:
        print(f"\n-- {row['path']}:{a}-{b}")
        print("\n".join(lines[a-1:b]))
    if row["path"].endswith("I131Loader648.lean"):
        print("""
/-- Public comparison accessor for the frozen local lookup. -/
def capturedUnique670 (files : List OriginalFile) (path : String) : Option OriginalFile :=
  uniqueFile files path

theorem capturedUnique670_eq (files : List OriginalFile) (path : String) :
    capturedUnique670 files path =
      (match files.filter (fun f => f.path == path) with
       | [f] => some f
       | _ => none) := rfl
""")
    print("end " + ns[len("namespace "):] + "\n")
