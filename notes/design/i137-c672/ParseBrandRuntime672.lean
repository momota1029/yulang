import ParseBrand672
open ParseBrand672

def sample : Occurrence := ⟨[8, 1, 0], ⟨20, 3, 1157⟩, 23⟩

def aliasAt (path : List Nat) : Occurrence :=
  ⟨path, ⟨20, 75, 1202⟩, 0⟩

def verify (label : String) (ok : Bool) : IO Unit := do
  if !ok then throw (IO.userError label)
  IO.println s!"PASS {label}"

def main : IO Unit := do
  let twin := {sample with key := {sample.key with brand := 21}}
  verify "original round trip" (sample.encode.decode == sample)
  verify "permissible same-brand clone" (assemble 20 [sample, sample.encode.decode])
  verify "same bytes/range from foreign parse" (!assemble 20 [sample, twin])
  verify "reused green coordinate with fresh brand" (sample.key != twin.key)
  let a := aliasAt [8,1,2]
  let b := aliasAt [8,1,3]
  verify "same-brand zero-width sibling keys alias" (a.key == b.key)
  verify "positional rows still distinguish them" (a.encode != b.encode)
  let field : Occurrence := ⟨[8,1,1], ⟨20, 3, 1180⟩, 7⟩
  verify "adjacent nonempty siblings differ even with reused allocation label" (sample.key != field.key)
  verify "assembled three children cannot borrow a foreign field"
    (!assemble 20 [sample, {field with key := {field.key with brand := 21}}, a])
