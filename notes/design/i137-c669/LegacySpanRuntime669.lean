import LegacyGap669
open Dots.I137.C669

/-- Independently measures a literal final line. This selects an input
span for the exact old reader. It is not a copy of the C651 packer. -/
def lastBytes (b : ByteArray) : Option (Nat × Nat) := do
  if b.data.back? != some 10 then none else
    let hi := b.size - 1
    let p := (List.range hi).reverse.find? (fun i => b.data[i]? == some 10)
    return ((p.map (· + 1)).getD 0,hi)

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected C661 and C662 fixture directories")
  let old : System.FilePath := ⟨a⟩
  let extra : System.FilePath := ⟨b⟩
  for (dir,path,v651,v669) in [
    (old,"entry.yu",true,true),
    (old,"extra-space.yu",false,true),
    (old,"reserved-argument.yu",true,false),
    (old,"open-block-comment.yu",true,false),
    (old,"line-comment.yu",false,false),
    (old,"utf8-prefix.yu",true,true),
    (extra,"field-if-with-reserved-argument.yu",true,false)
  ] do
    let raw ← IO.FS.readBinFile (dir/path)
    let some (lo,hi) := lastBytes raw | throw (IO.userError (path++": missing physical final line"))
    let before := Archived651.readOccurrence [⟨path,raw⟩] ⟨path,21,lo,hi⟩
    let after := (fullCall raw.data.toList).isSome
    unless before == v651 && after == v669 do
      throw (IO.userError s!"{path}: old={before}, modeled={after}")
    IO.println s!"PASS {path}: measured original [{lo},{hi}), C651 span reader {before}, C669 raw model {after}"
