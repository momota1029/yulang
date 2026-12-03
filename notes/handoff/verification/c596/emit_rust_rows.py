#!/usr/bin/env python3
"""Print a Lean constant from the independent production CST dump, not Lean rows."""
import json, sys
from pathlib import Path

def lit(s: str) -> str:
    # Source fixture has no C0 controls other than separators; form Lean UTF-8 literals.
    assert not any(ord(c) < 32 for c in s)
    return json.dumps(s, ensure_ascii=False)

out = []
for line in Path(sys.argv[1]).read_text().splitlines():
    fields = line.split("\t")
    if fields[0] != "ROW":
        continue
    _,file,idx,kind,rawleft,rawright,left,right,atoms = fields
    tokens = ", ".join(lit(bytes.fromhex(a).decode()) for a in atoms.split(",") if a)
    out.append(f'  ⟨{lit(file)}, {idx}, {lit(kind)}, ⟨{rawleft},{rawright}⟩, ⟨{left},{right}⟩, [{tokens}]⟩')
print('''import Yulang.GeneralDeclarativeI65I74SurfaceA2S1File596

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA1Goal570 (Span)

structure RustRow where
  file : String
  idx : Nat
  kind : String
  raw : Span
  authored : Span
  atoms : List String
  deriving DecidableEq, Repr

/-- Generated independently from the actual Rust parser, from its CST alone. -/
def rustRows : List RustRow :=
[
''' + ",\n".join(out) + "\n]\n\nend Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596")
