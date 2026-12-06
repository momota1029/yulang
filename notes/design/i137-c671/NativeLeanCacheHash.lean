import Lake
open Lake

def main (args : List String) : IO Unit := do
  let [manifest] := args | throw (IO.userError "pass paths manifest")
  for row in (← IO.FS.readFile manifest).splitOn "\n" do
    if !row.isEmpty then
      let [src, obj] := row.splitOn "\t" | throw (IO.userError row)
      let textHash ← computeTextFileHash ⟨src⟩
      let objHash ← computeBinFileHash ⟨obj⟩
      IO.println s!"{src}\t{textHash.hex}\t{objHash.hex}"
